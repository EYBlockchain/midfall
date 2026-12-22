/-!
# Midfall.Reference.Exec.Error: the errors and panics of the Rust verifier

## Purpose
Ports the error type of `proofs/src/plonk/error.rs` and adds `Fault`, the result of a failed
run of the ported verifier: a typed Rust error or a Rust panic. Layer: Reference, the Rust
verifier written as Lean functions (docs/SPEC.md §2.3, §3). Every other file of `Exec`
returns its failures as a `Fault`, so nearly all of them import this one.

## Main definitions
* `ColumnAny`, `TableColumn`: empty stand-ins for the column payloads of two error variants
  that only the prover raises.
* `IoErrorKind`: the kinds of `io::Error` the verifier can observe through the transcript.
* `TableError`: `enum TableError` (`proofs/src/plonk/error.rs:99-108`).
* `Error`: `enum Error` (`proofs/src/plonk/error.rs:7-42`), every variant in source order.
* `Fault`: a typed `Error`, or a panic tagged with the Rust source site of the panic.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
`io::Error` is reduced to a closed set of kinds (`IoErrorKind`); the verifier never reads the
message of an `io::Error`, only whether a call failed and, through the conformance harness,
its kind. The payloads of `ColumnNotInPermutation` and `TableError` are empty structures:
those variants are raised only by the prover.

## References
docs/SPEC.md §2.3. Rust: `proofs/src/plonk/error.rs:7-42` and `:99-108`;
`proofs/src/transcript/mod.rs:166-175` (`assert_empty`). docs/port-audit.md, review table
"Exec/Error.lean, Types.lean, Features.lean". Port conventions R1 to R10: module docstring of
`Midfall/Reference/Exec/Arith.lean`.
-/

namespace Midfall.Halo2

/-- rust: proofs/src/plonk/circuit.rs:35 `Column<Any>`, the payload of
    `Error::ColumnNotInPermutation`. An empty stand-in: only the prover raises that
    variant, so the column is never inspected. -/
structure ColumnAny where

/-- rust: proofs/src/plonk/circuit.rs:581 `TableColumn`, the payload of `TableError`.
    An empty stand-in: only the prover raises table errors. -/
structure TableColumn where

/-- rust: proofs/src/plonk/error.rs:21 (`Error::Transcript(io::Error)`). The Rust
    side carries an `io::Error`; the verifier can only observe a handful of kinds
    through the Keccak transcript, so the port keeps a closed set of kinds:
    `Transcript(io::Error)` becomes `transcript (k : IoErrorKind)`. -/
inductive IoErrorKind where
  | unexpectedEof
  /-- rust: proofs/src/transcript/mod.rs:172 the trailing-bytes failure in
      assert_empty is built with ErrorKind::NotFound, not UnexpectedEof. The
      distinction is observable only in the error class, which the conformance
      harness compares, so it is kept rather than merged into `other`. -/
  | notFound
  | other

/-- rust: proofs/src/plonk/error.rs:99-108 (TableError) -/
inductive TableError where
  | columnNotAssigned (col : TableColumn)
  | unevenColumnLengths (a : TableColumn × Nat) (b : TableColumn × Nat)
  | usedColumn (col : TableColumn)
  | overwriteDefault (col : TableColumn) (default : String) (val : String)

/-- rust: proofs/src/plonk/error.rs:7-42 (Error). All variants, in source order
    (port rule R1). Variants only the prover can reach are kept: the port is
    line-faithful, and pruning them would make the error classes diverge from
    the reference. -/
inductive Error where
  | synthesis (msg : String)
  | invalidInstances
  | constraintSystemFailure
  | boundsFailure
  | opening
  | transcript (k : IoErrorKind)
  | notEnoughRowsAvailable (current_k : Nat)
  | instanceTooLarge
  | notEnoughColumnsForConstants
  | columnNotInPermutation (col : ColumnAny)
  | tableError (e : TableError)
  | srsError (srs_k circuit_k : Nat)

/-- A verifier failure: a typed error, or a panic site (port rule R4). -/
inductive Fault where
  | error (e : Error)
  | panic (site : String)

end Midfall.Halo2
