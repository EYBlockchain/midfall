//! **The mode `recheck KEY_DIR CALLS_JSON`**: stage 4 of `formal/docs/EXTRACTION-PLAN.md`, the
//! link from the patched crate of `formal/extraction` to the pinned one.
//!
//! ## What
//!
//! `CALLS_JSON` is one file of `formal/corpus/plain-proofs` or `formal/corpus/accumulator-proofs`:
//! calls of a generated verifier, each with the verdict `rust.proof` that the pinned Rust verifier
//! gave when the file was written. `KEY_DIR` is the folder of the same key in
//! `formal/corpus/pin-outputs`. This mode computes the `proof` verdict of every call again, with the
//! Rust verifier of the tree that this program is built against, prints one line per call (`equal`
//! or `DIFFERENT`, the verdict now, the call's name) and then one line of summary, and exits with 0
//! only if every verdict is the recorded one and the key is the recorded one.
//!
//! Built against the pin (`33281c58`), it is the control: it must reproduce every recorded verdict.
//! Built against the patched copy that `formal/extraction/apply.sh` makes, it tests that the patches
//! do not change what the verifier says. `formal/extraction/rusttest/run.sh` does both builds' work.
//!
//! ## How the recorded verdicts are made again
//!
//! A verdict is a function of the key, the calldata and the verifier; the key is rebuilt and the
//! calldata is read from the file:
//!
//! 1. **The key is rebuilt as the recording program built it**: the same circuit, the same SRS
//!    `ParamsKZG::unsafe_setup(k, ChaCha8Rng::seed_from_u64(0x5eed))` ([crate::srs]), the same `k`;
//!    key generation is deterministic. The recording programs are `direct::proofs` of
//!    `formal/corpus/direct-outputs/helper.patch` for `plain-proofs` (the standard-library circuits
//!    through `prove` below, the shapes through `keygen_pk` and `create_proof`), and
//!    [crate::accumulator_proofs::run] for `accumulator-proofs`. [fresh] follows them line by line.
//!    That the key is the recorded one is checked: its `vk.json` (the same encoder as the recording,
//!    [verifying_key_json]) must equal `KEY_DIR/vk.json`, whose `transcript_repr_be_hex` is the
//!    key's own hash.
//! 2. **One fresh proof gives the layout**, which places of the contract's proof are points (G1,
//!    128 bytes) and which are scalars (Fr, 32 bytes): [Judge::without_contracts] reads it from the
//!    proof in its native and its contract's form, with the helper's own [slots], as [Judge::new]
//!    does with `native` and `first`. Proof bytes are not deterministic (the pinned prover draws a
//!    random number from the system), but the layout depends on the key only. The fresh proof is
//!    made like the first valid proof of the recording (same witness, same instance), and its own
//!    verdict is printed before the summary (`fresh proof: accept`, except for
//!    `ethereum-signature`).
//! 3. **Each recorded calldata** is read from the file: a call has `calldata` in hex, or `of` (an
//!    earlier call) and `set` (byte offsets and the bytes written there), as in `direct::replay` of
//!    `helper.patch`.
//! 4. **The verdict** is [Judge::proof], the helper's function, unchanged: the form of the call and
//!    its public inputs (`reject: not the form of a call`, `reject: a public input is not reduced`),
//!    the native proof (`reject: a point or scalar`), then `prepare`, `assert_empty` and the pairing
//!    (`reject: prepare`, `reject: bytes left`, `reject: pairing`, `accept`) under `catch_unwind`
//!    (`reject: panic`). These are exactly the strings of `rust.proof`.
//!
//! Only `rust.proof` is compared: it is the answer of the verifier that the patches change and that
//! the extraction translates. Of the other two recorded answers, `contract` is the Rust generator's
//! text run in revm, which no patch touches, so no contract is compiled or run here; `accumulator`
//! is midnight-circuits' `Accumulator::check`, which ends in the same `DualMSM::check` as the
//! proof's pairing (`Guard::verify`), and is not compared.
//!
//! **`ethereum-signature`**: the pinned verifier panics on its valid proof (finding A5 of
//! `formal/docs/contract-improvements.md`), so its recorded verdicts are `reject: panic` for every
//! call that reaches `prepare`; they must be equal too. The panic's message is printed after the
//! verdict, for reading only: patch kind K7 may drop a panic's text, never the panic.
//!
//! ## What changed in the helper's other files (all marked where they are)
//!
//! - `main.rs`: the mode, the module, `calls` in every build (as in `helper.patch`).
//! - `calls.rs`: [Judge::without_contracts]; [Judge::proof] public. Also the hunk of `helper.patch`
//!   that makes the accumulator encoding an `Option` (the keys of `plain-proofs` have none).
//! - `accumulator_proofs.rs`: four items `pub(crate)`; the `helper.patch` hunk for the `Option`.
//! - `circuits/*.rs`: the hunks of `helper.patch` that add `proved` (a valid proof of each
//!   standard-library circuit, the witness of the pin's own example) and `shapes_with_instance`.
//!   They call `crate::direct::{Proved, prove}`: `main.rs` names this module `direct` as well.
use crate::{Params, SEED, calls::*, circuits::*, conformance_json::*, kvk, srs};
use halo2_solidity_verifier::*;
use midnight_curves::Bls12;
use midnight_proofs::{
    plonk::{create_proof, keygen_pk},
    poly::kzg::KZGCommitmentScheme,
    transcript::{CircuitTranscript, Transcript},
};
use midnight_zk_stdlib::{MidnightVK, Relation};
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use serde_json::{Value as J, json};
use sha3::Keccak256;
use std::{collections::BTreeMap, fs, path::Path, sync::Mutex};

/// A proof of a standard-library circuit. Copied verbatim from `direct.rs` of `helper.patch`, where
/// the circuits' `proved` functions expect it.
pub struct Proved { vk: MidnightVK, instance: Vec<F>, proof: Vec<u8> }

/// A valid proof of `r` on `instance` and `witness`, with the key of `setup_vk`: verbatim from
/// `direct.rs` of `helper.patch` (the recording of `plain-proofs`).
pub fn prove<R: Relation>(p: &Params, r: R, instance: R::Instance, witness: R::Witness) -> Proved {
    let vk = midnight_zk_stdlib::setup_vk(p, &r);
    let pk = midnight_zk_stdlib::setup_pk(&r, &vk);
    let proof = midnight_zk_stdlib::prove::<R, Keccak256>(p, &pk, &r, &instance, witness, ChaCha8Rng::seed_from_u64(SEED)).expect("a proof");
    Proved { vk, instance: R::format_instance(&instance).unwrap(), proof }
}

/// A recorded key, rebuilt, with one fresh valid proof of it.
struct Fresh {
    /// The SRS of the key (`srs(k)`).
    params: Params,
    /// The verifying key that `prepare` is given.
    vk: Vk,
    /// The accumulator in the public inputs, for the keys of `accumulator-proofs`.
    enc: Option<AccumulatorEncoding>,
    /// The public inputs of the fresh proof; their number is the key's.
    instance: Vec<F>,
    /// The fresh proof in the native form (the transcript's bytes).
    native: Vec<u8>,
}

/// **The key of the recorded file `key`**, rebuilt as the recording program built it, and one fresh
/// valid proof. `None` for a name that no recording program writes.
///
/// - The standard-library circuits: `go(name, k, &circuit::proved)` of `direct::proofs` in
///   `helper.patch`, with the same `k`; `srs(k)` because the build has no
///   `outer-single-h-commitment`.
/// - `shape-<i>-<name>`: the loop over `shapes_with_instance` of `direct::proofs`; committed
///   instance column `[0]`, the public one `[public]`, the prover's random generator seeded with
///   `SEED`.
/// - `public-words-*--acc-*`: `make` of [crate::accumulator_proofs::run], for the same `n`, encoding
///   and cases; the fresh proof is the one of the first case, made as `run` makes it.
fn fresh(key: &str) -> Option<Fresh> {
    let stdlib = |k: u32, f: &dyn Fn(&Params) -> Proved| {
        let p = srs(k);
        let x = f(&p);
        Fresh { vk: x.vk.vk().clone(), params: p, enc: None, instance: x.instance, native: x.proof }
    };
    Some(match key {
        "poseidon" => stdlib(6, &poseidon::proved),
        "native-gadget" => stdlib(11, &native_gadget::proved),
        "ecc-ops" => stdlib(11, &ecc_ops::proved),
        "schnorr-sig" => stdlib(11, &schnorr_sig::proved),
        "rsa-signature" => stdlib(12, &rsa_signature::proved),
        "sha-preimage" => stdlib(13, &sha_preimage::proved),
        "hybrid-mt" => stdlib(13, &hybrid_mt::proved),
        "membership" => stdlib(14, &membership::proved),
        "bitcoin-signature" => stdlib(15, &bitcoin_signature::proved),
        "ethereum-signature" => stdlib(15, &ethereum_signature::proved),
        k if k.starts_with("shape-") => {
            let (_, k, c, public) = shapes::shapes_with_instance().into_iter().enumerate()
                .find(|(i, (name, ..))| format!("shape-{}-{}", i + 1, name.replace(' ', "-")) == key)?.1;
            let p = srs(k);
            let pk = keygen_pk(kvk(&p, &c, k), &c).unwrap();
            let cols: [&[F]; 2] = [&[F::from(0)], &[public]];
            let mut t = CircuitTranscript::<Keccak256>::init();
            create_proof::<F, KZGCommitmentScheme<Bls12>, _, _>(&p, &pk, &[c], 1, &[&cols], &mut ChaCha8Rng::seed_from_u64(SEED), &mut t).expect("a proof");
            Fresh { vk: pk.get_vk().clone(), params: p, enc: None, instance: vec![public], native: t.finalize() }
        }
        #[cfg(feature = "truncated-challenges")]
        k if k.starts_with("public-words") => {
            use crate::{accumulator_proofs::{point_and_scalar, point_pair, prove as prove_words}, circuits::shapes::public_words_with};
            use ff::Field;
            use midnight_circuits::verifier::{BlstrsEmulation, fixed_bases};
            use midnight_proofs::plonk::keygen_vk_with_k;
            let k = 6;
            let p = srs(k);
            let tau = F::random(ChaCha8Rng::seed_from_u64(SEED));
            let bases = |vk: &Vk| fixed_bases::<BlstrsEmulation>("self_vk", vk);
            let keygen = |n: usize| keygen_vk_with_k::<F, KZGCommitmentScheme<Bls12>, _>(&p, &public_words_with(vec![F::ZERO; n]), k).unwrap();
            let (n, enc) = match key {
                "public-words-8--acc-point-pair" => (8, AccumulatorEncoding::point_pair(0, 7, 56)),
                "public-words-12--acc-point-and-scalar" => (12, AccumulatorEncoding::new(0, 7, 56)),
                // the circuit has as many public words as there are bases (as in `run`)
                "public-words--acc-point-and-scalar-fixed-tail" => (12 + bases(&keygen(12)).len(), AccumulatorEncoding::new(0, 7, 56)),
                _ => return None,
            };
            let c = public_words_with(vec![F::ZERO; n]);
            let pk = keygen_pk(keygen(n), &c).unwrap();
            let cases = match key {
                "public-words-8--acc-point-pair" => point_pair(tau),
                "public-words-12--acc-point-and-scalar" => point_and_scalar(tau, &bases(pk.get_vk()), false),
                _ => point_and_scalar(tau, &bases(pk.get_vk()), true),
            };
            let w = cases[0].1.clone();
            let native = prove_words(&p, &pk, &w, 1);
            Fresh { vk: pk.get_vk().clone(), params: p, enc: Some(enc), instance: w, native }
        }
        _ => return None,
    })
}

/// The message of the last panic, kept by the hook that [run] installs while it judges (instead of
/// the default hook's printing to stderr, once per call of `ethereum-signature`).
static LAST_PANIC: Mutex<Option<String>> = Mutex::new(None);

/// [Judge::proof] on `cd`, with the message of its panic if it panicked.
fn judge(j: &Judge, cd: &[u8]) -> (String, Option<String>) {
    LAST_PANIC.lock().unwrap().take();
    let v = j.proof(cd);
    (v, LAST_PANIC.lock().unwrap().take())
}

/// The calldata of a recorded call: its `calldata`, or that of its call `of` with the bytes of `set`
/// written at their offsets (as `direct::replay` of `helper.patch` reads them).
fn calldata(c: &J, earlier: &BTreeMap<String, Vec<u8>>) -> Vec<u8> {
    match c["calldata"].as_str() {
        Some(h) => hex::decode(h).unwrap(),
        None => {
            let mut cd = earlier[c["of"].as_str().unwrap()].clone();
            for (at, v) in c["set"].as_object().unwrap() {
                let (at, v) = (at.parse::<usize>().unwrap(), hex::decode(v.as_str().unwrap()).unwrap());
                cd[at..at + v.len()].copy_from_slice(&v);
            }
            cd
        }
    }
}

/// The mode: see the module's documentation. Returns the exit code: 0 when every recorded verdict
/// was made again and the key is the recorded one, 1 otherwise, 2 for a key it does not know.
pub fn run(key_dir: &Path, calls_json: &Path) -> i32 {
    let file: J = serde_json::from_str(&fs::read_to_string(calls_json).unwrap()).unwrap();
    let key = file["key"].as_str().unwrap();
    assert_eq!(Some(key), key_dir.file_name().and_then(|n| n.to_str()), "KEY_DIR is not the folder of the key {key}");
    let Some(f) = fresh(key) else { println!("{key}: no recording program writes this key"); return 2 };

    // the key: its `vk.json`, written as `emit` of the helper writes it, against the recorded one
    let mut v = verifying_key_json(&f.vk, f.instance.len(), 1);
    v["truncated_challenges"] = json!(cfg!(feature = "truncated-challenges"));
    let recorded: J = serde_json::from_str(&fs::read_to_string(key_dir.join("vk.json")).unwrap()).unwrap();
    let same_key = v == recorded;

    // the layout, from the fresh proof in its two forms
    let mut cfg = GeneratorConfig::new(f.instance.len(), 1);
    if let Some(e) = f.enc { cfg = cfg.with_accumulator(e) }
    let packed = SolidityGenerator::new(&f.params, &f.vk, cfg).repack_proof(&f.native).unwrap();
    let j = Judge::without_contracts(&f.vk, f.params.verifier_params(), f.enc, f.instance.len(), &f.native, &packed);

    let default_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|info| {
        *LAST_PANIC.lock().unwrap() = Some(info.to_string().replace('\n', " "));
    }));
    let note = |p: Option<String>| p.map(|m| format!("  [{m}]")).unwrap_or_default();

    let (own, own_panic) = judge(&j, &encode_calldata(&packed, &f.instance));
    let (mut earlier, mut equal, mut different) = (BTreeMap::<String, Vec<u8>>::new(), 0, 0);
    for c in file["calls"].as_array().unwrap() {
        let name = c["name"].as_str().unwrap();
        let cd = calldata(c, &earlier);
        let want = c["rust"]["proof"].as_str().unwrap();
        let (got, panic) = judge(&j, &cd);
        if got == want {
            equal += 1;
            println!("equal     {got} | {name}{}", note(panic));
        } else {
            different += 1;
            println!("DIFFERENT {got} (recorded: {want}) | {name}{}", note(panic));
        }
        earlier.insert(name.into(), cd);
    }
    std::panic::set_hook(default_hook);

    println!("fresh proof: {own}{}", note(own_panic));
    println!("SUMMARY {key}: {} calls, {equal} equal, {different} different; key {}",
        equal + different, if same_key { "= vk.json" } else { "DIFFERENT from vk.json" });
    if different == 0 && same_key { 0 } else { 1 }
}
