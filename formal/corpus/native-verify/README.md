# Does the native verifier accept the native prover's proofs?

A small Rust program that proves and then verifies one circuit with midfall's own prover and
verifier, on a test setup drawn from a public seed. It changes no Rust source. It was written to
settle finding A5 of `docs/contract-improvements.md`.

**To run it:** copy this folder; rename `Cargo.toml.txt`, with `PIN_TREE` replaced by a checkout of
the pin `33281c58`; put `main.rs` in `src/`. Copy `ethereum_signature.rs` and `schnorr_sig.rs` from
`../pin-outputs/helper/src/circuits/` to `src/` with two edits: `fn main()` becomes `pub fn main()`,
and `srs_for_test(&relation, …)` becomes `crate::srs(&relation, …)`. Copy
`../pin-outputs/helper/Cargo.lock.txt` to `Cargo.lock`, with the package name changed. Then

    cargo build --offline --release
    target/release/ethsig schnorr_sig      # the control
    target/release/ethsig ethereum

**Result (2026-12-22, Rust 1.90.0, without truncated challenges):** `schnorr_sig` ends with exit code
0. `ethereum` makes its proof, then the verifier panics (exit code 101):

    thread 'main' panicked at proofs/src/plonk/verifier.rs:410:25:
    insertion index (is 24) should be <= len (is 22)
