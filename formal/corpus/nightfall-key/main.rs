//! Rebuilds Nightfall's wrap verifying key from the deployed key contract and Moonlight's circuit.
//!
//! The commitments and the setup points are the deployed ones. The constraint system comes from the
//! circuit: `VerifyingKey::read` runs its `configure`, which has no parameter, and hashes the whole
//! key. That hash must be word 0 of the deployed contract; if it is not, nothing is written.
//!
//! Usage: nightfall-key KEY.sol OUT_DIR [VERIFIER.sol TESTS.t.sol]   (see README.md)
//!
//! With the last two arguments it also writes `calls.json`: Nightfall's own proofs, and changed
//! copies of them, with the verdicts of the pinned Rust verifier and of the deployed contract.
mod calls;
mod conformance_json;
mod nightfall_calls;
use conformance_json::*;
use group::{Curve, Group, UncompressedEncoding, prime::PrimeCurveAffine};
use halo2_solidity_verifier::*;
use midnight_curves::{Bls12, G1Affine, G1Projective, G2Affine, G2Projective};
use midnight_proofs::{plonk::Circuit, poly::kzg::params::ParamsKZG, utils::SerdeFormat};
use moonlight_aggregation::{
    VkData,
    proof_recursion::{RecursiveCurve, wrap_keygen_circuit},
};
use serde_json::{Value as J, json};
use std::{collections::BTreeMap, fs, path::Path};

/// The key contract's words, by offset; the offsets must be 0, 32, 64, …
fn payload(sol: &str) -> Vec<[u8; 32]> {
    let mut m = BTreeMap::new();
    for l in sol.lines() {
        if let Some(r) = l.trim().strip_prefix("mstore(add(payload, 0x") {
            let (off, r) = r.split_once("), 0x").expect("a word");
            let v = hex::decode(&r[..64]).unwrap();
            let old = m.insert(usize::from_str_radix(off, 16).unwrap(), v);
            assert!(old.is_none(), "offset written twice");
        }
    }
    m.into_iter().enumerate().map(|(i, (off, v))| {
        assert_eq!(off, 32 * i, "a gap in the payload");
        v.try_into().unwrap()
    }).collect()
}

/// One coordinate: 16 zero bytes, then 48 bytes over two words.
fn coord(w: &[[u8; 32]]) -> Vec<u8> {
    assert_eq!(w[0][..16], [0; 16], "a coordinate with high bytes");
    [&w[0][16..], &w[1][..]].concat()
}

/// A point from its uncompressed encoding: on the curve and in the subgroup.
fn point<A: UncompressedEncoding + PrimeCurveAffine>(b: &[u8]) -> A::Curve {
    let mut e = A::Uncompressed::default();
    e.as_mut().copy_from_slice(b);
    let p = Option::<A>::from(A::from_uncompressed(&e)).expect("a point").to_curve();
    let minus_one = -<A::Scalar as ff::Field>::ONE;
    assert!(p * minus_one == -p, "not in the subgroup");
    p
}

/// A G1 point from its four words.
fn g1(w: &[[u8; 32]]) -> G1Projective {
    let mut b = [coord(&w[0..2]), coord(&w[2..4])].concat();
    if b.iter().all(|x| *x == 0) { b[0] = 0x40; }
    point::<G1Affine>(&b)
}

/// A G2 point from its eight words: x0, x1, y0, y1 in the contract, x1, x0, y1, y0 in the encoding.
fn g2(w: &[[u8; 32]]) -> G2Projective {
    let b = [coord(&w[2..4]), coord(&w[0..2]), coord(&w[6..8]), coord(&w[4..6])].concat();
    point::<G2Affine>(&b)
}

fn g2_eip(p: G2Projective) -> String {
    __test_only_g2_to_u256s(&p.to_affine()).iter()
        .map(|w| hex::encode(w.to_be_bytes::<32>())).collect()
}

fn num(w: &[u8; 32]) -> usize {
    assert_eq!(w[..24], [0; 24]);
    u64::from_be_bytes(w[24..].try_into().unwrap()) as usize
}

/// The key whose circuit is what `_make` returns; `_make` is not called.
fn read_key<C, M>(_make: M, bytes: &[u8]) -> Vk
where
    C: Circuit<F>,
    M: Fn(&VkData<F>, &[String], &BTreeMap<String, RecursiveCurve>) -> C,
{
    Vk::read::<_, C>(&mut &bytes[..], SerdeFormat::Processed, C::Params::default()).expect("the key")
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let sol = fs::read_to_string(&a[1]).unwrap();
    let out = Path::new(&a[2]);
    let w = payload(&sol);
    let (ni, k) = (num(&w[1]), num(&w[2]));
    println!("payload {} words, {ni} public inputs, k = {k}", w.len());

    // How many commitments there are is a fact of the circuit. A first key is read for it, with the
    // point at infinity everywhere; nothing but its constraint system is used.
    let shape = {
        let infinity = [vec![0xc0], vec![0; 47]].concat();
        let no_fixed = vec![3, k as u8, 0, 0, 0, 0];
        read_key(wrap_keygen_circuit::<21, 8>, &[no_fixed, infinity.repeat(4096)].concat())
    };
    let nf = shape.cs().num_fixed_columns();
    let np = shape.cs().permutation().get_columns().len();
    println!("circuit: {nf} fixed columns, {np} permutation columns, degree {}", shape.cs().degree());

    let start = w.len() - 4 * (nf + np);
    let points: Vec<G1Projective> = w[start..].chunks(4).map(g1).collect();
    // the format of `VerifyingKey::write`: version, k, number of fixed commitments, all commitments
    let mut b = vec![3u8, k as u8];
    b.extend((nf as u32).to_le_bytes());
    for p in &points { b.extend(hex::decode(point_hex(p)).unwrap()) }
    let vk = read_key(wrap_keygen_circuit::<21, 8>, &b);
    assert_eq!(vk.fixed_commitments().len(), nf);
    assert_eq!(vk.permutation().commitments().len(), np);

    let (got, want) = (be_hex(&vk.transcript_repr()), hex::encode(w[0]));
    println!("digest of the rebuilt key: 0x{got}\ndigest in the contract:    0x{want}");
    if got != want {
        println!("THE KEY IS NOT THE DEPLOYED ONE");
        std::process::exit(1);
    }

    // The setup points of the contract. The generator reads nothing else of the setup.
    let (h, neg) = (g2(&w[16..24]), g2(&w[24..32]));
    assert_eq!(h, G2Projective::generator());
    assert_eq!(g1(&w[12..16]), G1Projective::generator());
    let g = vec![G1Projective::generator(); 2];
    let params = ParamsKZG::<Bls12>::from_parts(1, g.clone(), Some(g), h, -neg);

    let cfg = GeneratorConfig::new(ni, 1).with_accumulator(AccumulatorEncoding::point_pair(11, 7, 56));
    let put = |n: &str, s: &str| { fs::create_dir_all(out).unwrap(); fs::write(out.join(n), s).unwrap() };
    let putj = |n: &str, j: &J| put(n, &(serde_json::to_string_pretty(j).unwrap() + "\n"));
    putj("vk.json", &verifying_key_json(&vk, ni, 1));
    putj("cs.json", &constraint_system_json(vk.cs(), "nightfall-key (Moonlight a7fc1be, pin 33281c58)"));
    putj("params.json", &json!({"schema":1,"curve":"BLS12-381","max_k":k,"srs_kind":"deployed",
        "g1_compressed_hex":point_hex(&G1Projective::generator()),
        "g2_compressed_hex":g2_hex(&h),"s_g2_compressed_hex":g2_hex(&-neg),
        "g2_eip_hex":g2_eip(h),"neg_s_g2_eip_hex":g2_eip(neg)}));
    putj("generator_config.json", &json!({
        "num_instances":ni,"num_committed_instances":1,
        "accumulator":{"offset":11,"num_limbs":7,"num_limb_bits":56,"kind":"PointPair"},
        "render":{"vk":"Separate","quotient":"Inline","trace":false,"gas_checkpoints":false},
        "features":{"truncated-challenges":true,"in-circuit-fewer-point-sets":false,
          "outer-fewer-point-sets":OUTER_FEWER_POINT_SETS_ENABLED,
          "outer-single-h-commitment":OUTER_SINGLE_H_COMMITMENT_ENABLED}}));

    // The pinned Rust generator on the rebuilt key: a check of the key that does not use Lean.
    let gen_ = SolidityGenerator::try_new(&params, &vk, cfg).unwrap_or_else(|e| panic!("{e}"));
    let r = gen_.render(RenderOptions { vk: RenderVk::Separate, ..Default::default() }).unwrap();
    put("Halo2Verifier.sol", &r.verifier);
    put("Halo2VerifyingKey.sol", r.verifying_key.as_ref().unwrap());
    let e = gen_.proof_evaluation_counts();
    putj("proof_evaluation_counts.json", &json!({"committed_instance":e.committed_instance,"computed_instance":e.computed_instance,"advice":e.advice,"fixed":e.fixed,
      "simple_selector_fixed":e.simple_selector_fixed,"permutation_common":e.permutation_common,"permutation_product":e.permutation_product,"permutation_sets":e.permutation_sets,
      "lookup_multiplicity":e.lookup_multiplicity,"lookup_helper":e.lookup_helper,"lookup_accumulator":e.lookup_accumulator,"trash":e.trash,"dummy":e.dummy}));
    if let [_, _, _, verifier, tests] = &a[..] {
        let read = |p: &str| fs::read_to_string(p).unwrap();
        let enc = cfg.accumulator.unwrap();
        putj("calls.json", &nightfall_calls::calls(&vk, params.verifier_params(), enc, ni, &sol, &read(verifier), &read(tests)));
    }
    println!("written to {}", out.display());
}
