//! Calls of a generated verifier, each with what Rust says about it:
//!
//! * `proof`: the pinned verifier (`prepare`, all bytes read, the pairing check) on the native proof
//!   and the public inputs that the calldata carries;
//! * `accumulator`: `Accumulator::check` on the accumulator in the public inputs;
//! * `contract`: the generated contract, compiled with solc and called in revm, whose precompiles
//!   compute the real pairing.
//!
//! The Lean test `formal/test/accumulator` runs the port and the contract's meaning on the same
//! calls. Shared by this helper and by `corpus/nightfall-key`.
#![allow(dead_code)]
use crate::conformance_json::{F, Vk, be_hex, point_hex};
use ff::{Field, PrimeField};
use group::{Group, UncompressedEncoding, prime::PrimeCurveAffine};
use halo2_solidity_verifier::{AccumulatorEncoding, AccumulatorEncodingKind, CallOutcome, Evm, compile_solidity};
use midnight_circuits::verifier::{Accumulator, BlstrsEmulation, Msm, fixed_bases};
use midnight_curves::{Bls12, Fp, G1Affine, G1Projective};
use midnight_proofs::{
    plonk::prepare,
    poly::{commitment::Guard, kzg::{KZGCommitmentScheme, params::ParamsVerifierKZG}},
    transcript::{CircuitTranscript, Hashable, Transcript},
};
use num_bigint::BigUint;
use serde_json::{Value as J, json};
use sha3::Keccak256;
use std::{collections::BTreeMap, panic::{AssertUnwindSafe, catch_unwind}};

pub type Params = ParamsVerifierKZG<Bls12>;
type Acc = Accumulator<BlstrsEmulation>;

/// What stands at a place of the proof.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Slot { G1, Fr }

/// Where the proof starts in the calldata: selector, two offsets, the length.
pub const PROOF: usize = 0x64;

pub fn fr_be(b: &[u8]) -> Option<F> {
    let mut le: Vec<u8> = b.to_vec();
    le.reverse();
    let mut r = <F as PrimeField>::Repr::default();
    r.as_mut().copy_from_slice(&le);
    Option::from(F::from_repr(r))
}

/// A point from its 128 bytes: on the curve, in the subgroup; zeros are the identity.
pub fn g1(b: &[u8]) -> Option<G1Projective> {
    if b.iter().all(|x| *x == 0) { return Some(G1Projective::identity()) }
    if b[..16].iter().chain(&b[64..80]).any(|x| *x != 0) { return None }
    let mut e = <G1Affine as UncompressedEncoding>::Uncompressed::default();
    e.as_mut().copy_from_slice(&[&b[16..64], &b[80..]].concat());
    // the three first bits are flags in this format, and no bits of a coordinate
    if e.as_ref()[0] & 0xe0 != 0 { return None }
    let p = Option::<G1Affine>::from(G1Affine::from_uncompressed(&e))?;
    let p = p.to_curve();
    (p * -F::ONE == -p).then_some(p)
}

/// The kinds of the places of a valid proof, from its native form. There a point has 48 bytes and the
/// identity starts with 0xc0. In the contract's form the identity is 128 zero bytes, which four zero
/// scalars in a row are too, so that form alone does not tell the kinds.
pub fn slots(native: &[u8], proof: &[u8]) -> Vec<Slot> {
    let (mut n, mut at, mut out) = (0, 0, vec![]);
    while at < proof.len() {
        let mut le = proof[at..at + 32].to_vec();
        le.reverse();
        if native[n..].starts_with(&le) { out.push(Slot::Fr); n += 32; at += 32 }
        else {
            let p = hex::decode(point_hex(&g1(&proof[at..at + 128]).expect("a point"))).unwrap();
            assert!(native[n..].starts_with(&p), "place {} is neither a scalar nor a point", out.len());
            out.push(Slot::G1); n += 48; at += 128
        }
    }
    assert_eq!(n, native.len());
    out
}

/// Byte offsets of the slots in the calldata.
pub fn offsets(kinds: &[Slot]) -> Vec<(usize, Slot)> {
    kinds.iter().scan(PROOF, |at, k| {
        let here = *at;
        *at += if *k == Slot::G1 { 128 } else { 32 };
        Some((here, *k))
    }).collect()
}

/// The native proof with these messages.
fn native(proof: &[u8], kinds: &[Slot]) -> Option<Vec<u8>> {
    let mut out = vec![];
    for (at, k) in offsets(kinds) {
        let b = &proof[at - PROOF..];
        match k {
            Slot::G1 => out.extend(hex::decode(point_hex(&g1(&b[..128])?)).unwrap()),
            Slot::Fr => out.extend(<F as Hashable<Keccak256>>::to_bytes(&fr_be(&b[..32])?)),
        }
    }
    Some(out)
}

/// One accumulator coordinate from its two words: the field element plus one.
fn coord(a: &F, b: &F) -> Option<[u8; 48]> {
    let n = |x: &F| BigUint::from_bytes_be(&hex::decode(be_hex(x)).unwrap());
    let one = BigUint::from(1u8);
    let p = {
        let mut m = (-Fp::ONE).to_bytes_be().to_vec();
        *m.last_mut().unwrap() += 1; // p is odd: no carry
        BigUint::from_bytes_be(&m)
    };
    if n(a).bits() > 224 || n(b).bits() > 168 { return None }
    let v = n(a) + (n(b) << 224u32);
    if v >= p { return None }
    let bytes = ((v + one) % p).to_bytes_be();
    let mut out = [0; 48];
    out[48 - bytes.len()..].copy_from_slice(&bytes);
    Some(out)
}

/// A point of an accumulator from its four words. The identity has no such words.
fn acc_point(w: &[F]) -> Option<G1Projective> {
    let (x, y) = (coord(&w[0], &w[1])?, coord(&w[2], &w[3])?);
    let b = [&[0; 16][..], &x[..], &[0; 16][..], &y[..]].concat();
    if b.iter().all(|x| *x == 0) { None } else { g1(&b) }
}

/// **The accumulator in the public inputs**, or none. Rust has the encoder of this format and no
/// decoder (the circuit binds the words); this one is written from the encoder.
pub fn read_accumulator(enc: &AccumulatorEncoding, vk: &Vk, inst: &[F]) -> Option<Acc> {
    let w = &inst[enc.offset..];
    let none = BTreeMap::new;
    match enc.kind {
        AccumulatorEncodingKind::PointPair => {
            let side = |w: &[F]| Some(Msm::new(&[acc_point(w)?], &[F::ONE], &none()));
            if w.len() != 8 { return None }
            Some(Acc::new(side(&w[..4])?, side(&w[4..])?))
        }
        AccumulatorEncodingKind::PointAndScalar => {
            let side = |w: &[F]| if w[4] == F::ONE { Some(G1Projective::identity()) }
                else if w[4] == F::ZERO { acc_point(w) } else { None };
            let names: Vec<String> = fixed_bases::<BlstrsEmulation>("self_vk", vk).into_keys().collect();
            let tail = &w[12..];
            if !tail.is_empty() && tail.len() != names.len() { return None }
            let fixed = names.into_iter().zip(tail.iter().copied()).collect();
            Some(Acc::new(Msm::new(&[side(w)?], &[w[5]], &none()),
                Msm::new(&[side(&w[6..])?], &[w[11]], &fixed)))
        }
    }
}

/// A verifier with its key and its two deployed contracts.
pub struct Judge<'a> {
    pub vk: &'a Vk,
    pub params: Params,
    pub enc: Option<AccumulatorEncoding>,
    pub ni: usize,
    pub kinds: Vec<Slot>,
    evm: Evm,
    verifier: halo2_solidity_verifier::revm::primitives::Address,
}

impl<'a> Judge<'a> {
    /// `native` and `proof` are one valid proof, in the native and in the contract's form: they give
    /// the kinds of the places.
    pub fn new(vk: &'a Vk, params: Params, enc: Option<AccumulatorEncoding>, ni: usize, native: &[u8], proof: &[u8],
        key_sol: &str, verifier_sol: &str) -> Self {
        let mut evm = Evm::default();
        let key = evm.create(compile_solidity(key_sol));
        let verifier = evm.create_with_address_arg(compile_solidity(verifier_sol), key);
        Judge { vk, params, enc, ni, kinds: slots(native, proof), evm, verifier }
    }

    /// **Added for `formal/extraction/rusttest`** (stage 4 of `formal/docs/EXTRACTION-PLAN.md`): a
    /// judge of the `proof` verdict alone. It learns the kinds of the places exactly as [Judge::new]
    /// does, from one valid proof in its two forms, but deploys no contract: no solc, no revm call.
    /// The EVM is the empty default and the verifier's address is zero, so [Judge::contract] (and
    /// [Judge::call], which calls it) must not be used on such a judge; [Judge::proof] does not
    /// touch either field.
    pub fn without_contracts(vk: &'a Vk, params: Params, enc: Option<AccumulatorEncoding>, ni: usize,
        native: &[u8], proof: &[u8]) -> Self {
        Judge { vk, params, enc, ni, kinds: slots(native, proof), evm: Evm::default(), verifier: Default::default() }
    }

    /// The public inputs and the proof, if the calldata has the form of a call.
    fn parse<'b>(&self, cd: &'b [u8]) -> Result<(&'b [u8], Vec<F>), &'static str> {
        let len = offsets(&self.kinds).iter().map(|e| if e.1 == Slot::G1 { 128 } else { 32 }).sum::<usize>();
        let word = |n: usize| BigUint::from(n).to_bytes_be();
        let is = |at: usize, n: usize| BigUint::from_bytes_be(&cd[at..at + 32]).to_bytes_be() == word(n);
        if cd.len() != PROOF + len + 32 * (self.ni + 1) || cd[..4] != [0x1e, 0x8e, 0x1e, 0x13]
            || !is(4, 0x40) || !is(0x24, 0x60 + len) || !is(0x44, len) || !is(PROOF + len, self.ni) {
            return Err("not the form of a call");
        }
        let inst = cd[PROOF + len + 32..].chunks(32).map(fr_be).collect::<Option<Vec<F>>>()
            .ok_or("a public input is not reduced")?;
        Ok((&cd[PROOF..PROOF + len], inst))
    }

    /// The `proof` verdict of a calldata (unchanged from the helper; public since
    /// `formal/extraction/rusttest`, whose mode `recheck` calls it on the recorded calls).
    pub fn proof(&self, cd: &[u8]) -> String {
        let (proof, inst) = match self.parse(cd) { Ok(x) => x, Err(e) => return format!("reject: {e}") };
        let Some(native) = native(proof, &self.kinds) else { return "reject: a point or scalar".into() };
        let run = || -> Result<(), &'static str> {
            let mut t = CircuitTranscript::<Keccak256>::init_from_bytes(&native);
            let guard = prepare::<F, KZGCommitmentScheme<Bls12>, CircuitTranscript<Keccak256>>(
                self.vk, &[&[G1Projective::identity()]], &[&[&inst]], &mut t).map_err(|_| "prepare")?;
            t.assert_empty().map_err(|_| "bytes left")?;
            guard.verify(&self.params).map_err(|_| "pairing")
        };
        match catch_unwind(AssertUnwindSafe(run)) {
            Ok(Ok(())) => "accept".into(),
            Ok(Err(e)) => format!("reject: {e}"),
            Err(_) => "reject: panic".into(),
        }
    }

    fn accumulator(&self, cd: &[u8]) -> &'static str {
        let Ok((_, inst)) = self.parse(cd) else { return "none" };
        match self.enc.and_then(|e| read_accumulator(&e, self.vk, &inst)) {
            None => "none",
            Some(a) if a.check(&self.params, &fixed_bases::<BlstrsEmulation>("self_vk", self.vk)) => "accept",
            Some(_) => "reject",
        }
    }

    fn contract(&mut self, cd: &[u8]) -> &'static str {
        match self.evm.try_call_with_gas(self.verifier, cd.to_vec(), 5_000_000_000) {
            CallOutcome::Success { output, .. } if output == [vec![0; 31], vec![1]].concat() => "accept",
            CallOutcome::Success { .. } => "returned another value",
            _ => "reject",
        }
    }

    /// A call with its three verdicts. `of` is the name of the call whose calldata it changes.
    pub fn call(&mut self, name: &str, cd: Vec<u8>, of: Option<(&str, &[u8])>) -> J {
        let data = match of {
            Some((base, b)) if b.len() == cd.len() => {
                let set: BTreeMap<String, String> = (0..cd.len()).step_by(32).filter_map(|i| {
                    let r = i..(i + 32).min(cd.len());
                    (cd[r.clone()] != b[r.clone()]).then(|| (i.to_string(), hex::encode(&cd[r])))
                }).collect();
                json!({"of": base, "set": set})
            }
            _ => json!({"calldata": hex::encode(&cd)}),
        };
        let v = json!({"proof": self.proof(&cd), "accumulator": self.accumulator(&cd), "contract": self.contract(&cd)});
        println!("{name}: {v}");
        let mut out = json!({"name": name, "rust": v});
        out.as_object_mut().unwrap().extend(data.as_object().unwrap().clone());
        out
    }

    /// Changed copies of a call: every public input from `first_word` on, one place of the proof in
    /// every `step`, and the form of the call.
    pub fn tampered(&mut self, base: &str, cd: &[u8], first_word: usize, step: usize) -> Vec<J> {
        let r = BigUint::from_bytes_be(&hex::decode(be_hex(&-F::ONE)).unwrap()) + 1u8;
        let plus = |cd: &[u8], at: usize, n: &BigUint| {
            let v = (BigUint::from_bytes_be(&cd[at..at + 32]) + n).to_bytes_be();
            let mut out = cd.to_vec();
            out[at..at + 32].fill(0);
            out[at + 32 - v.len()..at + 32].copy_from_slice(&v);
            out
        };
        let one = BigUint::from(1u8);
        let inst = cd.len() - 32 * self.ni;
        let at = offsets(&self.kinds);
        let mut todo: Vec<(String, Vec<u8>)> = vec![];
        for i in first_word..self.ni { todo.push((format!("public input {i} plus 1"), plus(cd, inst + 32 * i, &one))) }
        todo.push(("public input 0 plus r".into(), plus(cd, inst, &r)));
        for (i, (o, k)) in at.iter().enumerate().step_by(step) {
            todo.push(match k {
                Slot::Fr => (format!("place {i}, a scalar, plus 1"), plus(cd, *o, &one)),
                Slot::G1 => {
                    let p = -g1(&cd[*o..*o + 128]).unwrap();
                    let mut out = cd.to_vec();
                    let e = <G1Projective as Hashable<Keccak256>>::to_input(&p);
                    out[*o..*o + 128].copy_from_slice(&e);
                    (format!("place {i}, a point, negated"), out)
                }
            });
        }
        let first = |k: Slot| at.iter().find(|e| e.1 == k).unwrap().0;
        let last = |k: Slot| at.iter().rev().find(|e| e.1 == k).unwrap().0;
        todo.push(("the first scalar plus r".into(), plus(cd, first(Slot::Fr), &r)));
        todo.push(("the first point, y plus 1".into(), plus(cd, first(Slot::G1) + 96, &one)));
        todo.push(("the last point, y plus 1".into(), plus(cd, last(Slot::G1) + 96, &one)));
        let mut zero = cd.to_vec();
        zero[last(Slot::G1)..][..128].fill(0);
        todo.push(("the last point, the identity".into(), zero));
        todo.push(("another selector".into(), { let mut c = cd.to_vec(); c[3] ^= 1; c }));
        todo.push(("one word more".into(), [cd, &[0; 32]].concat()));
        todo.push(("one word less".into(), cd[..cd.len() - 32].to_vec()));
        todo.into_iter().map(|(n, c)| self.call(&format!("{base}; {n}"), c, Some((base, cd)))).collect()
    }
}
