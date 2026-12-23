#![allow(dead_code, unused_imports, unexpected_cfgs, clippy::all)]
//! Drives the pinned Solidity verifier generator through its PUBLIC API only.
//! This copy, `formal/extraction/rusttest`, adds the mode `recheck` (stage 4 of the extraction
//! track): see `recheck.rs`, whose documentation lists every change to the helper.
mod conformance_json;
// formal/extraction/rusttest: `calls` in every build, as in `corpus/direct-outputs/helper.patch`.
mod calls;
// formal/extraction/rusttest: the mode `recheck` (stage 4 of `docs/EXTRACTION-PLAN.md`). The
// circuits' `proved` functions, taken from `helper.patch`, call `crate::direct::{Proved, prove}`,
// which `recheck` has; it is named `direct` here as well for them.
mod recheck;
use recheck as direct;
#[cfg(feature = "truncated-challenges")]
mod accumulator_proofs;
mod circuits { pub mod poseidon; pub mod rsa_signature; pub mod sha_preimage; pub mod hybrid_mt; #[cfg(feature = "truncated-challenges")] pub mod ivc;
  pub mod ecc_ops; pub mod bitcoin_signature; pub mod ethereum_signature; pub mod native_gadget; pub mod membership;
  pub mod schnorr_sig; pub mod shapes; pub mod defects; }
use circuits::*;
use conformance_json::*;
use ff::Field;
use group::{Curve, Group};
use halo2_solidity_verifier::*;
use midnight_curves::{Bls12, G1Projective, G2Projective};
use midnight_proofs::{plonk::{keygen_vk_with_k, Circuit}, poly::kzg::{params::ParamsKZG, KZGCommitmentScheme}, utils::SerdeFormat};
use midnight_zk_stdlib::{MidnightVK, Relation};
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use serde_json::{json, Value as J};
use sha3::{Digest, Keccak256};
use std::{collections::BTreeMap, fs, path::Path};

type Params = ParamsKZG<Bls12>;
const SEED: u64 = 0x5eed;
fn srs(k: u32) -> Params { Params::unsafe_setup(k, ChaCha8Rng::seed_from_u64(SEED)) }

fn g2_eip(p: G2Projective) -> String {
    __test_only_g2_to_u256s(&p.to_affine()).iter().map(|w| hex::encode(w.to_be_bytes::<32>())).collect()
}
fn params_json(p: &Params, k: u32) -> J {
    let s = F::random(ChaCha8Rng::seed_from_u64(SEED));
    assert_eq!(G2Projective::generator() * s, p.s_g2());
    json!({"schema":1,"curve":"BLS12-381","max_k":k,"srs_kind":"unsafe-seeded","srs_seed":SEED,
      "trapdoor_s_be_hex":be_hex(&s),"trapdoor_note":"PUBLIC test SRS; no soundness",
      "g1_compressed_hex":point_hex(&G1Projective::generator()),
      "g2_compressed_hex":g2_hex(&p.g2()),"s_g2_compressed_hex":g2_hex(&p.s_g2()),
      "g2_eip_hex":g2_eip(p.g2()),"neg_s_g2_eip_hex":g2_eip(-p.s_g2())})
}
fn n_public(vk: &MidnightVK) -> usize {
    // MidnightVK::write = architecture ++ k:u8 ++ nb_public_inputs:u32le ++ vk
    let mut b = Vec::new(); vk.write(&mut b, SerdeFormat::RawBytes).unwrap();
    let inner = vk.vk().to_bytes(SerdeFormat::RawBytes).len();
    let i = b.len() - inner - 4;
    assert_eq!(b[i - 1], vk.k());
    u32::from_le_bytes(b[i..i + 4].try_into().unwrap()) as usize
}

// ---- quotient program extraction from the emitted text -----------------------------------
fn hexnum(s: &str) -> usize { usize::from_str_radix(s.trim().trim_start_matches("0x"), 16).unwrap() }
fn after<'a>(t: &'a str, pat: &str) -> Option<&'a str> { t.find(pat).map(|i| &t[i + pat.len()..]) }
fn tok(s: &str) -> &str { let s = s.trim_start(); &s[..s.find(|c: char| !(c.is_ascii_hexdigit() || c == 'x')).unwrap_or(s.len())] }
pub fn payload_words(vk_sol: &str) -> Vec<u8> {
    let mut m = BTreeMap::new();
    for l in vk_sol.lines() {
        if let Some(r) = l.trim().strip_prefix("mstore(add(payload, ") {
            let off = hexnum(tok(r)); let v = tok(after(r, "), ").unwrap());
            assert!(m.insert(off, hex::decode(v.trim_start_matches("0x")).unwrap()).is_none());
        }
    }
    let mut out = Vec::new();
    for (off, v) in m { assert_eq!((off, v.len()), (out.len(), 32)); out.extend(v); }
    out
}
struct Prog { const_off: usize, prog_off: usize, bytes: Vec<u8>, consts: Vec<String> }
fn extract(ver: &str, vk_sol: &str) -> Option<Prog> {
    let vk_mptr = hexnum(tok(after(after(ver, " VK_MPTR = ").or_else(|| after(ver, "VK_MPTR ="))?, "")?));
    let c = hexnum(tok(after(ver, "let q_const_mptr := ")?));
    let p = hexnum(tok(after(ver, "let q_program_mptr := ")?));
    let len = hexnum(tok(after(ver, "let q_end := add(q_program_mptr, ")?));
    let pay = payload_words(vk_sol);
    Some(Prog { const_off: c - vk_mptr, prog_off: p - vk_mptr, bytes: pay[p - vk_mptr..p - vk_mptr + len].to_vec(),
        consts: pay[c - vk_mptr..p - vk_mptr].chunks(32).map(hex::encode).collect() })
}
/// Disassembly following QUOTIENT_OPCODE_TABLE (vm/mod.rs:676). Independent reader; not the crate's validator.
fn disasm(b: &[u8]) -> String {
    use std::fmt::Write;
    let u16_ = |i: usize| u16::from_be_bytes([b[i], b[i + 1]]) as usize;
    let mut i = 0; let mut s = String::new();
    while i < b.len() {
        let at = i; let op = b[i]; i += 1; let mut a: Vec<String> = vec![];
        macro_rules! w { () => {{ let v = u16_(i); i += 2; a.push(format!("{v:#x}")); v }} }
        macro_rules! c { () => {{ let v = b[i]; i += 1; a.push(format!("c{v}")); v }} }
        let name = match op {
            0x01 => { w!(); "push_const" } 0x02 => { a.push(hex::encode(&b[i..i + 4])); i += 4; "push_mem_literal" }
            0x03 => { a.push(format!("t{}", b[i])); i += 1; "push_mem_token" }
            0x04 => { a.push(format!("t{}+{}", b[i], hex::encode(&b[i + 1..i + 5]))); i += 5; "push_mem_token_offset" }
            0x05 => { w!(); "push_mem_u16" } 0x06 => "add", 0x07 => "mul", 0x08 => "neg",
            0x09 => { c!(); "push_const_u8" } 0x0a => "fold_main",
            0x0b => { a.push(format!("bucket={} gap={}", b[i], u16_(i + 1))); i += 3; "fold_selector" }
            0x0c => { c!(); "add_const_u8" } 0x0d => { c!(); "mul_const_u8" }
            0x0e => { w!(); "add_const" } 0x0f => { w!(); "mul_const" }
            0x10 => { w!(); "add_mem_u16" } 0x11 => { w!(); "mul_mem_u16" }
            0x12 => { w!(); w!(); c!(); "add_mul_mem_mem_const_u8" } 0x13 => { w!(); c!(); "add_mul_const_u8_mem_u16" }
            0x14 => { w!(); w!(); "add_mul_mem_mem" }
            0x15 => { let n = u16_(i); i += 2; for _ in 0..n { w!(); w!(); c!(); } "run_add_mul_mem_mem_const_u8" }
            0x16 => { let n = u16_(i); i += 2; for _ in 0..n { w!(); c!(); } "run_add_mul_const_u8_mem_u16" }
            0x19 => "native_permutation", 0x1b => { w!(); "native_identity" } 0x1f => "native_lookup",
            0x1c => { for _ in 0..7 { c!(); w!(); } "lin7" } 0x1d => { w!(); for _ in 0..7 { c!(); w!(); } "bilin7_row" }
            0x1e => { w!(); w!(); for _ in 0..13 { c!(); } "bilin7_pairwise" } 0x20 => "pow5",
            0x21 => {
                let f = b[i]; i += 1; a.push(format!("flags={f}"));
                if f & 1 != 0 { w!(); } if f & 2 != 0 { c!(); }
                let n = [b[i], b[i + 1], b[i + 2], b[i + 3], b[i + 4]]; i += 5; a.push(format!("counts(lin,row,pair,mem,prod)={n:?}"));
                for _ in 0..n[0] { for _ in 0..7 { c!(); w!(); } } for _ in 0..n[1] { w!(); for _ in 0..7 { c!(); w!(); } }
                for _ in 0..n[2] { w!(); w!(); for _ in 0..13 { c!(); } } for _ in 0..n[3] { c!(); w!(); }
                for _ in 0..n[4] { c!(); w!(); w!(); } "modarith7" }
            0x22 => { let (l, p) = (u16_(i), u16_(i + 2)); i += 4; a.push(format!("counts={l},{p}"));
                for _ in 0..l { w!(); c!(); } for _ in 0..p { w!(); w!(); c!(); } "affine_sum" }
            _ => panic!("unknown opcode {op:#x} at {at}"),
        };
        writeln!(s, "{at:05} {op:02x} {name}{}{}", if a.is_empty() { "" } else { " " }, a.join(" ")).unwrap();
    }
    assert_eq!(i, b.len()); s
}

fn source_json(s: &QuotientIdentitySource) -> J { match s {
    QuotientIdentitySource::Gate { gate_index, gate_name, constraint_index, constraint_name, polynomial_index } =>
        json!({"family":"gate","gate_index":gate_index,"gate_name":gate_name,"constraint_index":constraint_index,"constraint_name":constraint_name,"polynomial_index":polynomial_index}),
    QuotientIdentitySource::Permutation { identity_index } => json!({"family":"permutation","identity_index":identity_index}),
    QuotientIdentitySource::Lookup { identity_index, lookup_index, lookup_name } => json!({"family":"lookup","identity_index":identity_index,"lookup_index":lookup_index,"lookup_name":lookup_name}),
    QuotientIdentitySource::Trash { trash_index, trash_name } => json!({"family":"trash","trash_index":trash_index,"trash_name":trash_name}),
}}
fn target_json(t: &QuotientIdentityManifestTarget) -> J { match t {
    QuotientIdentityManifestTarget::Main => json!("main"),
    QuotientIdentityManifestTarget::Selector { selector_index, fixed_column } => json!({"selector_index":selector_index,"fixed_column":fixed_column}) }}
fn w256(x: &ruint::aliases::U256) -> String { format!("0x{x:064x}") }
fn cert_json(c: &QuotientCertificate) -> J {
    json!({"version":c.version,"gate_identities":c.gate_identities,"permutation_identities":c.permutation_identities,
      "lookup_identities":c.lookup_identities,"trash_identities":c.trash_identities,"simple_selector_cols":c.simple_selector_cols,
      "selector_tail_exponents":c.selector_tail_exponents,"vm_bytecode_hash":w256(&c.vm_bytecode_hash),
      "quotient_constants_hash":w256(&c.quotient_constants_hash),"certificate_hash":w256(&c.certificate_hash),
      "entries":c.entries.iter().map(|e| json!({"global_index":e.global_index,"source":source_json(&e.source),"target":target_json(&e.target),
         "selector_gap":e.selector_gap,"execution":format!("{:?}",e.execution),"expression_hash":w256(&e.expression_hash),
         "expression_encoding_len":e.expression_encoding_len})).collect::<Vec<_>>()})
}
fn put(d: &Path, n: &str, s: impl AsRef<[u8]>) { fs::create_dir_all(d).unwrap(); fs::write(d.join(n), s).unwrap() }
fn putj(d: &Path, n: &str, j: &J) { put(d, n, serde_json::to_string_pretty(j).unwrap() + "\n") }

#[derive(Clone, Copy)]
struct Opt { embedded: bool, external: bool, trace: bool, gas: bool }
const BASE: Opt = Opt { embedded: false, external: false, trace: false, gas: false };

fn emit(out: &Path, name: &str, p: &Params, k: u32, vk: &Vk, cfg: GeneratorConfig, o: Opt, inputs: bool) {
    let d = out.join(name);
    let g = SolidityGenerator::try_new(p, vk, cfg).unwrap_or_else(|e| panic!("{name}: {e}"));
    let diagnostics = RenderDiagnostics { trace: o.trace, gas_checkpoints: o.gas };
    let quotient = if o.external {
        let q = g.render_quotient_evaluator(diagnostics).unwrap();
        let mut evm = Evm::default(); let a = evm.create(compile_solidity_with_runs(&q, 1));
        RenderQuotient::ExternalPinned { runtime_len: evm.code_size(a), codehash: evm.code_hash(a) }
    } else { RenderQuotient::Inline };
    let r = g.render(RenderOptions { vk: if o.embedded { RenderVk::Embedded } else { RenderVk::Separate }, quotient, diagnostics }).unwrap();
    put(&d, "Halo2Verifier.sol", &r.verifier);
    if let Some(v) = &r.verifying_key { put(&d, "Halo2VerifyingKey.sol", v) }
    if let Some(q) = &r.quotient_evaluator { put(&d, "Halo2QuotientEvaluator.sol", q) }
    putj(&d, "generator_config.json", &json!({
        "num_instances":cfg.num_instances,"num_committed_instances":cfg.num_committed_instances,
        "accumulator":cfg.accumulator.map(|a| json!({"offset":a.offset,"num_limbs":a.num_limbs,"num_limb_bits":a.num_limb_bits,"kind":format!("{:?}",a.kind)})),
        "render":{"vk":if o.embedded {"Embedded"} else {"Separate"},
          "quotient":match quotient { RenderQuotient::Inline => json!("Inline"), RenderQuotient::ExternalPinned{runtime_len,codehash} => json!({"runtime_len":runtime_len,"codehash":w256(&codehash)}) },
          "trace":o.trace,"gas_checkpoints":o.gas},
        "features":{"truncated-challenges":cfg!(feature="truncated-challenges"),"in-circuit-fewer-point-sets":cfg!(feature="in-circuit-fewer-point-sets"),
          "outer-fewer-point-sets":OUTER_FEWER_POINT_SETS_ENABLED,"outer-single-h-commitment":OUTER_SINGLE_H_COMMITMENT_ENABLED}}));
    let c = g.quotient_certificate();
    if let Some(v) = &r.verifying_key {
        let ev = r.quotient_evaluator.as_ref().unwrap_or(&r.verifier);
        // the evaluator does not define VK_MPTR; take it from the verifier
        let vkm = after(&r.verifier, " VK_MPTR = ").unwrap(); let t = format!(" VK_MPTR = {};\n{ev}", tok(vkm));
        let q = extract(&t, v).expect("program location");
        // diagnostics.rs:174 and 399-415: keccak(domain ++ len_u64_be ++ bytes)
        let h = |dom: &[u8], b: &[u8]| format!("0x{}", hex::encode(Keccak256::new().chain_update(dom).chain_update((b.len() as u64).to_be_bytes()).chain_update(b).finalize()));
        assert_eq!(h(b"midfall.qcert.bytecode.v1", &q.bytes), w256(&c.vm_bytecode_hash), "{name}: program");
        let mut cb = (q.consts.len() as u64).to_be_bytes().to_vec(); for w in &q.consts { cb.extend(hex::decode(w).unwrap()) }
        assert_eq!(h(b"midfall.qcert.constants.v1", &cb), w256(&c.quotient_constants_hash), "{name}: constants");
        put(&d, "quotient_program.hex", hex::encode(&q.bytes) + "\n");
        put(&d, "quotient_program.txt", disasm(&q.bytes));
        putj(&d, "quotient_constants.json", &json!({"payload_offset":format!("{:#x}",q.const_off),"program_payload_offset":format!("{:#x}",q.prog_off),"program_len":q.bytes.len(),"constants_be_hex":q.consts}));
        println!("{name}: program {} bytes, {} constants, verifier {} vk {}", q.bytes.len(), q.consts.len(), r.verifier.len(), v.len());
    }
    putj(&d, "quotient_certificate.json", &cert_json(&c));
    if inputs {
        let mut v = verifying_key_json(vk, cfg.num_instances, cfg.num_committed_instances);
        v["truncated_challenges"] = json!(cfg!(feature = "truncated-challenges")); // the shared encoder hard-codes true
        putj(&d, "vk.json", &v);
        putj(&d, "cs.json", &constraint_system_json(vk.cs(), "pin-corpus helper (public API of the pin 33281c58)"));
        putj(&d, "params.json", &params_json(p, k));
        let e = g.proof_evaluation_counts();
        putj(&d, "proof_evaluation_counts.json", &json!({"committed_instance":e.committed_instance,"computed_instance":e.computed_instance,"advice":e.advice,"fixed":e.fixed,
          "simple_selector_fixed":e.simple_selector_fixed,"permutation_common":e.permutation_common,"permutation_product":e.permutation_product,"permutation_sets":e.permutation_sets,
          "lookup_multiplicity":e.lookup_multiplicity,"lookup_helper":e.lookup_helper,"lookup_accumulator":e.lookup_accumulator,"trash":e.trash,"dummy":e.dummy}));
    }
}
fn std_circuit<R: Relation>(out: &Path, name: &str, k: u32, r: R, suffix: &str, switches: bool) {
    let p = srs(k); let vk = midnight_zk_stdlib::setup_vk(&p, &r); let n = n_public(&vk);
    let cfg = GeneratorConfig::new(n, 1);
    emit(out, &format!("{name}{suffix}"), &p, k, vk.vk(), cfg, BASE, true);
    if switches {
        emit(out, &format!("{name}--trace"), &p, k, vk.vk(), cfg, Opt { trace: true, ..BASE }, false);
        emit(out, &format!("{name}--gas-checkpoints"), &p, k, vk.vk(), cfg, Opt { gas: true, ..BASE }, false);
        emit(out, &format!("{name}--embedded-vk"), &p, k, vk.vk(), cfg, Opt { embedded: true, ..BASE }, false);
        emit(out, &format!("{name}--external-quotient"), &p, k, vk.vk(), cfg, Opt { external: true, ..BASE }, false);
    }
}
fn kvk<C: Circuit<F>>(p: &Params, c: &C, k: u32) -> Vk { keygen_vk_with_k::<F, KZGCommitmentScheme<Bls12>, _>(p, c, k).unwrap() }

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let out = Path::new(&a[2]);
    match a[1].as_str() {
        "std" => {
            std_circuit(out, "poseidon", 6, poseidon::relation(), "", true);
            std_circuit(out, "native-gadget", 11, native_gadget::relation(), "", false);
            std_circuit(out, "ecc-ops", 11, ecc_ops::relation(), "", false);
            std_circuit(out, "schnorr-sig", 11, schnorr_sig::relation(), "", false);
            std_circuit(out, "rsa-signature", 12, rsa_signature::relation(), "", false);
            std_circuit(out, "sha-preimage", 13, sha_preimage::relation(), "", false);
            std_circuit(out, "hybrid-mt", 13, hybrid_mt::relation(), "", false);
            std_circuit(out, "membership", 14, membership::relation(), "", false);
            std_circuit(out, "bitcoin-signature", 15, bitcoin_signature::relation(), "", false);
            std_circuit(out, "ethereum-signature", 15, ethereum_signature::relation(), "", false);
        }
        "feature" => std_circuit(out, "poseidon", 6, poseidon::relation(), &a[3], false),
        "shapes" => {
            for (i, (name, k, c)) in shapes::shapes().into_iter().enumerate() {
                let p = srs(k); let vk = kvk(&p, &c, k);
                let n = format!("shape-{}-{}", i + 1, name.replace(' ', "-"));
                emit(out, &n, &p, k, &vk, GeneratorConfig::new(1, 1), BASE, true);
            }
            let acc = |o| AccumulatorEncoding::new(o, 7, 56);
            let k = 6; let p = srs(k);
            let run = |n: usize, name: &str, a: Option<AccumulatorEncoding>| {
                let vk = kvk(&p, &shapes::public_words(n), k);
                let mut c = GeneratorConfig::new(n, 1); if let Some(a) = a { c = c.with_accumulator(a) }
                emit(out, name, &p, k, &vk, c, BASE, true);
                1 + vk.fixed_commitments().len() + vk.permutation().commitments().len()
            };
            let bases = run(12, "public-words-12--acc-none", None);
            run(12, "public-words-12--acc-point-and-scalar", Some(acc(0)));
            run(8, "public-words-8--acc-point-pair", Some(AccumulatorEncoding::point_pair(0, 7, 56)));
            run(12 + bases, "public-words--acc-point-and-scalar-fixed-tail", Some(acc(0)));
        }
        #[cfg(feature = "truncated-challenges")]
        "ivc" => {
            let p19 = srs(19); let p20 = srs(20);
            let vk = ivc::decider_vk(&p19, &p20); let n = n_public(&vk);
            let c = GeneratorConfig::new(n, 1).with_accumulator(AccumulatorEncoding::new(4, 7, 56));
            emit(out, "ivc-decider", &p20, 20, vk.vk(), c, BASE, true);
            emit(out, "ivc-decider--trace", &p20, 20, vk.vk(), c, Opt { trace: true, ..BASE }, false);
            emit(out, "ivc-decider--gas-checkpoints", &p20, 20, vk.vk(), c, Opt { gas: true, ..BASE }, false);
            emit(out, "ivc-decider--external-quotient", &p20, 20, vk.vk(), c, Opt { external: true, ..BASE }, false);
            emit(out, "ivc-decider--acc-none", &p20, 20, vk.vk(), GeneratorConfig::new(n, 1), BASE, false);
            // Nightfall's exact GeneratorConfig (19 instances, pair at 11); here only a rendering of the text, the circuit does not expose such a pair.
            emit(out, "ivc-decider--acc-point-pair", &p20, 20, vk.vk(), GeneratorConfig::new(19, 1).with_accumulator(AccumulatorEncoding::point_pair(11, 7, 56)), BASE, false);
        }
        "defect" => {
            let p = srs(5);
            let go = |s: defects::Spec| { let vk = kvk(&p, &defects::Defect(s), 5);
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let g = SolidityGenerator::new(&p, &vk, GeneratorConfig::new(1, 1));
                    let r = g.render(RenderOptions { vk: RenderVk::Separate, ..Default::default() }).unwrap();
                    let v = r.verifying_key.unwrap(); let n = extract(&r.verifier, &v).unwrap().consts.len(); (r.verifier, v, n)
                })).map_err(|e| e.downcast_ref::<String>().cloned().or(e.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default()) };
            for two in [false, true] { for fillers in 245..262 {
                let s = defects::Spec { leading: 4, decoys: 6, fillers, two_const: two, ..Default::default() };
                match go(s) { Ok((_, _, n)) => println!("defect1 two_const={two} fillers={fillers}: ok, {n} constants"), Err(e) => println!("defect1 two_const={two} fillers={fillers}: PANIC {e}") }
            }}
            for (leading, shared, tag) in [(0, true, "inline-shared"), (0, false, "inline-control"), (4, true, "native-shared"), (4, false, "native-control")] {
                let s = defects::Spec { leading, limb: true, shared_prefix: shared, ..Default::default() };
                match go(s) { Ok((v, k, _)) => { put(&out.join(tag), "Halo2Verifier.sol", v); put(&out.join(tag), "Halo2VerifyingKey.sol", k); println!("defect2 {tag}: rendered") }
                    Err(e) => println!("defect2 {tag}: PANIC {e}") }
            }
        }
        #[cfg(feature = "truncated-challenges")]
        "accumulator-proofs" => accumulator_proofs::run(out),
        // formal/extraction/rusttest: `recheck KEY_DIR CALLS_JSON` (see `recheck.rs`)
        "recheck" => std::process::exit(recheck::run(out, Path::new(&a[3]))),
        "srs" => for k in a[4..].iter().map(|k| k.parse::<u32>().unwrap()) {
            let mut b = Vec::new(); srs(k).write_custom(&mut b, SerdeFormat::RawBytesUnchecked).unwrap();
            put(out, &format!("{}{k}", a[3]), b);
        },
        x => panic!("unknown mode {x}"),
    }
}
