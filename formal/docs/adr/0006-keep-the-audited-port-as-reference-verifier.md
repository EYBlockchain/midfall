# Keep the existing Lean port as the Reference verifier

The Lean port of the Rust verifier on `formal/baseline` stays the Reference verifier after an audit
pass, and is not rewritten. Fidelity to Rust cannot be proved, only tested and reviewed, and the
port's comments record the mistakes earlier reviews found; a rewrite would lose that history.
Extraction with Aeneas is attempted only after v1. Its goal is a proof that the extracted
verifier and the port give the same verdict; the port stays the Reference verifier. (Changed
2026-12-22, PLAN.md §3, decision 67; before, it was a time-boxed cross-check.)

## Consequences

- The Reference verifier is `prepare`, then a check that the proof bytes are fully consumed, then
  `Guard::verify`, and, when an accumulator is configured, the accumulator check from
  `circuits/src/verifier/accumulator.rs`. Every Rust error or panic counts as rejection. The
  verifying-key digest is an opaque input.
- The audit pass re-syncs the port to the pin, moves test fixtures out of the definition files, and
  re-runs conformance against traces exported from Rust.
- The link from the port to the Rust code is a named trusted assumption.
- From the rest of `formal/baseline`, only audited modules are copied: the Yul semantics and its
  bridge, the weakest-precondition engine, the assumption files and the calldata codec. The
  lowering proofs, the text port of the generator and the `Compiler/` tree are left behind.
