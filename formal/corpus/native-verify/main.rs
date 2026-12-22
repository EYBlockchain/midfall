//! Prove and verify with the native Rust prover and verifier. The parameters are generated from a
//! public seed (a test setup): the question is only whether the verifier accepts honest proofs.
#![allow(dead_code, unused_imports, clippy::all)]
mod ethereum_signature;
mod schnorr_sig;
use midnight_curves::Bls12;
use midnight_proofs::poly::kzg::params::ParamsKZG;
use rand::SeedableRng;
pub fn srs<R: midnight_zk_stdlib::Relation>(r: &R, k: Option<u32>) -> ParamsKZG<Bls12> {
    let k = k.unwrap_or_else(|| midnight_zk_stdlib::optimal_k(r));
    ParamsKZG::unsafe_setup(k, rand_chacha::ChaCha8Rng::seed_from_u64(7))
}
fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("schnorr_sig") => schnorr_sig::main(),
        Some("ethereum") => ethereum_signature::main(),
        _ => panic!("schnorr_sig | ethereum"),
    }
}
