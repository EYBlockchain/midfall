# Keep the existing Lean port as the Reference verifier

The Lean port of the Rust verifier on `formal/baseline` stays the Reference verifier after an audit
pass, and is not rewritten. Fidelity to Rust cannot be proved, only tested and reviewed, and the
port's comments record the mistakes earlier reviews found; a rewrite would lose that history.
There is no extraction with Aeneas. A trial showed that the tool refuses the verifier as a whole
(`docs/AENEAS-PLAN.md`). In its place single functions of the port are run against Rust's own on random
inputs (`corpus/function-runs/`). (Changed 2026-12-22, PLAN.md §3, decision 109; decision 67 had planned
a proof that the port equals an extraction.)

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
