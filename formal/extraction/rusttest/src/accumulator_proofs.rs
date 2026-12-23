//! Proofs with an accumulator, for the three recorded keys `public-words-*--acc-*`: the circuit binds
//! arbitrary public words, so the prover can make a proof for every value of an accumulator, wrong
//! ones included. What the contract does with them is then decided by the accumulator alone.
use crate::{Params, SEED, calls::*, circuits::shapes::public_words_with, conformance_json::*, srs};
use ff::Field;
use group::{Curve, Group};
use halo2_solidity_verifier::*;
use midnight_circuits::{
    ecc::curves::CircuitCurve,
    types::{AssignedField, Instantiable},
    verifier::{Accumulator, AssignedAccumulator, BlstrsEmulation, Msm, fixed_bases},
};
use midnight_curves::{Bls12, Fp, G1Projective};
use midnight_proofs::{
    plonk::{create_proof, keygen_pk, keygen_vk_with_k},
    poly::kzg::KZGCommitmentScheme,
    transcript::{CircuitTranscript, Transcript},
};
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use serde_json::{Value as J, json};
use sha3::Keccak256;
use std::{collections::BTreeMap, path::Path};

// `formal/extraction/rusttest`: `Cases`, `point_pair`, `point_and_scalar` and `prove` are
// `pub(crate)` (private in the helper) so that the mode `recheck` (`recheck.rs`) makes its proof
// of the layout from the same first case as `run` below. Nothing else here changed.
pub(crate) type Cases = Vec<(&'static str, Vec<F>)>;

fn coords(p: &G1Projective) -> (Fp, Fp) { p.coordinates().unwrap_or((Fp::ZERO, Fp::ZERO)) }
fn words(x: &Fp, y: &Fp) -> Vec<F> {
    [AssignedField::<F, Fp, G1Projective>::as_public_input(x), AssignedField::<F, Fp, G1Projective>::as_public_input(y)].concat()
}
/// A point of the curve that is not in the subgroup: the first x with a square on the right.
fn outside() -> (Fp, Fp) {
    (1u64..).find_map(|x| {
        let x = Fp::from(x);
        let y: Option<Fp> = Option::from((x * x * x + Fp::from(4)).sqrt());
        y.map(|y| (x, y))
    }).unwrap()
}

/// Two points without flags (Moonlight's encoding).
pub(crate) fn point_pair(tau: F) -> Cases {
    let g = G1Projective::generator();
    let (a, rng) = (F::from(0xabcdef), F::from(77));
    let pair = |l: G1Projective, r: G1Projective| {
        let ((a, b), (c, d)) = (coords(&l), coords(&r));
        [words(&a, &b), words(&c, &d)].concat()
    };
    let set = |mut w: Vec<F>, i: usize, v: F| { w[i] = v; w };
    let good = pair(g * a, g * (a * tau));
    let (ox, oy) = outside();
    vec![
        ("valid", good.clone()),
        ("valid, the generator", pair(g, g * tau)),
        ("swapped", pair(g * (a * tau), g * a)),
        ("wrong right side", pair(g * a, g * (a * tau + F::ONE))),
        ("right side negated", pair(g * a, -(g * (a * tau)))),
        ("both sides the identity", pair(g * F::ZERO, g * F::ZERO)),
        ("left side the identity", pair(g * F::ZERO, g * (a * tau))),
        ("right side the identity", pair(g * a, g * F::ZERO)),
        ("a bit above the first word", set(good.clone(), 0, good[0] + F::from(2).pow([224]))),
        ("a bit above the second word", set(good.clone(), 1, good[1] + F::from(2).pow([168]))),
        ("the largest coordinate", set(set(good.clone(), 0, F::from(2).pow([224]) - F::ONE), 1, F::from(2).pow([168]) - F::ONE)),
        ("a point off the curve", set(good.clone(), 2, good[2] + rng)),
        ("a point outside the subgroup", [words(&ox, &oy), good[4..].to_vec()].concat()),
        ("a point of order 3", [good[..4].to_vec(), words(&Fp::ZERO, &Fp::from(2))].concat()),
    ]
}

/// Two points with flags and scalars (`AssignedAccumulator`), and `n` scalars of fixed bases.
pub(crate) fn point_and_scalar(tau: F, bases: &BTreeMap<String, G1Projective>, tail: bool) -> Cases {
    let g = G1Projective::generator();
    let (a, s, t) = (F::from(0xabcdef), F::from(5), F::from(9).invert().unwrap());
    let zero: BTreeMap<String, F> = if tail { bases.keys().map(|n| (n.clone(), F::ZERO)).collect() } else { BTreeMap::new() };
    let mixed: BTreeMap<String, F> = zero.keys().enumerate().map(|(i, n)| (n.clone(), F::from(i as u64 + 3).pow([9]))).collect();
    let sum = |m: &BTreeMap<String, F>| m.iter().fold(G1Projective::identity(), |acc, (n, x)| acc + bases[n] * x);
    let acc = |l: (G1Projective, F), r: (G1Projective, F), m: &BTreeMap<String, F>|
        AssignedAccumulator::<BlstrsEmulation>::as_public_input(&Accumulator::new(
            Msm::new(&[l.0], &[l.1], &BTreeMap::new()), Msm::new(&[r.0], &[r.1], m)));
    let set = |mut w: Vec<F>, i: usize, v: F| { w[i] = v; w };
    let good = acc((g * a, s), (g * (a * s * tau * t.invert().unwrap()), t), &zero);
    let id = G1Projective::identity();
    let trivial = acc((id, F::ONE), (id, F::ONE), &zero);
    let (ox, oy) = outside();
    let mut out = vec![
        ("valid", good.clone()),
        ("valid, scalars 1", acc((g * a, F::ONE), (g * (a * tau), F::ONE), &zero)),
        ("valid, both identities", trivial.clone()),
        ("valid, unused coordinates of an identity", set(trivial.clone(), 0, F::from(2).pow([230]))),
        ("valid, scalars 0", acc((g * a, F::ZERO), (g, F::ZERO), &zero)),
        ("swapped", acc((g * (a * tau), F::ONE), (g * a, F::ONE), &zero)),
        ("wrong left scalar", set(good.clone(), 5, s + F::ONE)),
        ("wrong right scalar", set(good.clone(), 11, t + F::ONE)),
        ("left side the identity", acc((id, F::ONE), (g, F::ONE), &zero)),
        ("a flag of 2", set(good.clone(), 4, F::from(2))),
        ("the right flag set", set(good.clone(), 10, F::ONE)),
        ("both flags set", set(set(good.clone(), 4, F::ONE), 10, F::ONE)),
        ("a bit above the first word", set(good.clone(), 0, good[0] + F::from(2).pow([224]))),
        ("the identity without its flag", set(trivial.clone(), 4, F::ZERO)),
        ("a point off the curve", set(good.clone(), 2, good[2] + F::ONE)),
        ("a point outside the subgroup", [words(&ox, &oy), good[4..].to_vec()].concat()),
        ("a point outside the subgroup, scalars 0",
            [words(&ox, &oy), vec![F::ZERO, F::ZERO], acc((g, F::ZERO), (g, F::ZERO), &zero)[6..].to_vec()].concat()),
    ];
    if tail {
        // the right side is t R + sum of the fixed bases, and must be tau times the left side
        let fixed = acc((g * a, F::ONE), (g * (a * tau) - sum(&mixed), F::ONE), &mixed);
        let last = fixed.len() - 1;
        let mut exchanged = fixed.clone();
        exchanged.swap(12, last);
        out.push(("valid, scalars of the fixed bases", fixed.clone()));
        out.push(("the scalar of -G changed", set(fixed.clone(), 12, fixed[12] + F::ONE)));
        out.push(("the last scalar changed", set(fixed.clone(), last, fixed[last] + F::ONE)));
        out.push(("two scalars exchanged", exchanged));
        out.push(("the fixed bases left out", acc((g * a, F::ONE), (g * (a * tau), F::ONE), &mixed)));
    }
    out
}

pub(crate) fn prove(p: &Params, pk: &midnight_proofs::plonk::ProvingKey<F, KZGCommitmentScheme<Bls12>>, w: &[F], n: u64) -> Vec<u8> {
    let zeros = vec![F::ZERO; w.len()];
    let cols: [&[F]; 2] = [&zeros, w];
    let mut t = CircuitTranscript::<Keccak256>::init();
    create_proof::<F, KZGCommitmentScheme<Bls12>, _, _>(p, pk, &[public_words_with(w.to_vec())], 1, &[&cols],
        &mut ChaCha8Rng::seed_from_u64(n), &mut t).expect("a proof");
    t.finalize()
}

pub fn run(out: &Path) {
    let k = 6;
    let p = srs(k);
    let tau = F::random(ChaCha8Rng::seed_from_u64(SEED));
    let make = |dir: &str, n: usize, enc: AccumulatorEncoding, cases: &dyn Fn(&Vk) -> Cases| {
        let c = public_words_with(vec![F::ZERO; n]);
        let vk = keygen_vk_with_k::<F, KZGCommitmentScheme<Bls12>, _>(&p, &c, k).unwrap();
        let pk = keygen_pk(vk, &c).unwrap();
        let g = SolidityGenerator::new(&p, pk.get_vk(), GeneratorConfig::new(n, 1).with_accumulator(enc));
        let r = g.render(RenderOptions { vk: RenderVk::Separate, ..Default::default() }).unwrap();
        println!("== {dir}");
        let cases = cases(pk.get_vk());
        let native = prove(&p, &pk, &cases[0].1, 1);
        let first = g.repack_proof(&native).unwrap();
        let mut j = Judge::new(pk.get_vk(), p.verifier_params(), Some(enc), n, &native, &first, r.verifying_key.as_ref().unwrap(), &r.verifier);
        let mut calls: Vec<J> = vec![];
        for (i, (name, w)) in cases.iter().enumerate() {
            assert_eq!(w.len(), n, "{name}");
            let cd = encode_calldata(&g.repack_proof(&prove(&p, &pk, w, i as u64 + 1)).unwrap(), w);
            calls.push(j.call(name, cd.clone(), None));
            if i == 0 { calls.extend(j.tampered(name, &cd, 0, 3)) }
        }
        std::fs::create_dir_all(out.join(dir)).unwrap();
        let text = serde_json::to_string_pretty(&json!({"schema": 1, "key": dir, "calls": calls})).unwrap() + "\n";
        std::fs::write(out.join(dir).join("calls.json"), text).unwrap();
    };
    let bases = |vk: &Vk| fixed_bases::<BlstrsEmulation>("self_vk", vk);
    make("public-words-8--acc-point-pair", 8, AccumulatorEncoding::point_pair(0, 7, 56), &|_| point_pair(tau));
    make("public-words-12--acc-point-and-scalar", 12, AccumulatorEncoding::new(0, 7, 56), &|vk| point_and_scalar(tau, &bases(vk), false));
    // the circuit has as many public words as there are bases; the number is that of the recorded key
    let n = 12 + {
        let vk = keygen_vk_with_k::<F, KZGCommitmentScheme<Bls12>, _>(&p, &public_words_with(vec![F::ZERO; 12]), k).unwrap();
        bases(&vk).len()
    };
    make("public-words--acc-point-and-scalar-fixed-tail", n, AccumulatorEncoding::new(0, 7, 56), &|vk| point_and_scalar(tau, &bases(vk), true));
}
