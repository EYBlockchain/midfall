//! Nightfall's own proofs as calls of its verifier, with Rust's verdicts.
//!
//! The proofs are the two "known-good" ones of Nightfall's Foundry test for the block size
//! (`MoonlightStatefulWrapVerifierB8.t.sol`): a full block, and a block with one client proof and
//! padding. The test gives the proof, the client words and 17 words of state and accumulator. The 19
//! public inputs are put together as `MoonlightStatefulWrapVerifier.verifyAndApply` does.
use crate::{calls::*, conformance_json::*};
use ff::Field;
use halo2_solidity_verifier::{AccumulatorEncoding, encode_calldata};
use num_bigint::BigUint;
use serde_json::{Value as J, json};
use sha3::{Digest, Keccak256};

fn word(hex_: &str) -> [u8; 32] { hex::decode(hex_).unwrap().try_into().unwrap() }

/// `name[i] = 0x…;`, for all i, in a part of the test.
fn table(text: &str, name: &str, n: usize) -> Vec<[u8; 32]> {
    let mut out = vec![[0; 32]; n];
    for l in text.lines() {
        if let Some(r) = l.trim().strip_prefix(&format!("{name}[")) {
            // the tests also change words, by other statements
            let Some((i, v)) = r.split_once("] = 0x") else { continue };
            out[i.parse::<usize>().unwrap()] = word(v.trim_end_matches(';'));
        }
    }
    out
}

/// The proof and the public inputs in one test contract.
fn fixture(text: &str) -> (Vec<u8>, Vec<F>) {
    let proof = hex::decode(text.split("hex\"").nth(1).unwrap().split('"').next().unwrap()).unwrap();
    let n = text.split("cpi = new uint256[](").nth(1).unwrap().split(')').next().unwrap().parse().unwrap();
    let client = table(text, "cpi", n);
    let saa = table(text, "saa", 17);
    let r = BigUint::from_bytes_be(&hex::decode(be_hex(&-F::ONE)).unwrap()) + 1u8;
    let hash = BigUint::from_bytes_be(&Keccak256::digest(client.concat())) % r;
    let hash = { let b = hash.to_bytes_be(); let mut w = [0; 32]; w[32 - b.len()..].copy_from_slice(&b); fr_be(&w).unwrap() };
    let state: Vec<F> = saa.iter().map(|w| fr_be(w).unwrap()).collect();
    // the polynomial of the client words, at the hash plus the subroot
    let at = hash + state[5];
    let poly = client.iter().rev().fold(F::ZERO, |acc, w| acc * at + fr_be(w).unwrap());
    (proof, [&state[..9], &[hash, poly], &state[9..]].concat())
}

/// `tests` is the text of the Foundry test, `key` and `verifier` those of the deployed contracts.
pub fn calls(vk: &Vk, params: Params, enc: AccumulatorEncoding, ni: usize, key: &str, verifier: &str, tests: &str) -> J {
    // one part for each contract with a proof
    let parts: Vec<&str> = tests.split("bytes internal constant ").skip(1).collect();
    assert_eq!(parts.len(), 2, "two proofs");
    let (full, padded) = (fixture(parts[0]), fixture(parts[1]));
    let mut j = Judge::new(vk, params, enc, ni, &full.0, key, verifier);
    let (a, b) = (encode_calldata(&full.0, &full.1), encode_calldata(&padded.0, &padded.1));
    let mut out = vec![j.call("a full block", a.clone(), None), j.call("a padded block", b.clone(), None)];
    // the proof of one block with the public inputs of the other; then only with the other's accumulator
    out.push(j.call("the full block's proof, the padded block's public inputs", encode_calldata(&full.0, &padded.1), None));
    let mixed = [&full.1[..enc.offset], &padded.1[enc.offset..]].concat();
    out.push(j.call("the full block with the padded block's accumulator", encode_calldata(&full.0, &mixed), None));
    let swapped = [&full.1[..enc.offset], &full.1[enc.offset + 4..], &full.1[enc.offset..enc.offset + 4]].concat();
    out.push(j.call("the full block with the accumulator's sides exchanged", encode_calldata(&full.0, &swapped), None));
    out.extend(j.tampered("a full block", &a, enc.offset - 2, 9));
    json!({"schema": 1, "key": "nightfall", "calls": out})
}
