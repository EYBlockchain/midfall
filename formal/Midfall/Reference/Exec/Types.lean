import Midfall.Reference.Exec.Error

/-!
# Midfall.Reference.Exec.Types: the messages a verifier reads

## Purpose
Declares `Msg`, one message the verifier reads from a proof: a G1 point or a scalar. It is in
the Reference layer (the Rust verifier as Lean functions; docs/SPEC.md §2.3, §3). The
message-level verifier (`verifyMsgs`, `decodeRust` in `Midfall/Reference/Exec/Native.lean`),
the transcript-log theory (`Exec/TranscriptLog.lean`) and the calldata conversion
(`Midfall/Reference/Verdict.lean`, `Midfall/Reference/Calldata/Codec.lean`) are stated over it.

## Main definitions
* `Msg`: a decoded verifier message, either a G1 point (`Msg.g1`) or a scalar (`Msg.fr`). Rust
  has no such type: the verifier reads points and scalars one at a time through
  `Transcript::read` (`proofs/src/transcript/mod.rs:149-154`).

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
docs/SPEC.md §2.3; docs/port-audit.md, review tables (`Msg`, "(none)": a Lean-only type).
-/

namespace Midfall.Halo2

/-- A decoded verifier message: an absorbed G1 point or a squeezed scalar. -/
inductive Msg (Fr G₁ : Type) where
  | g1 (P : G₁)
  | fr (s : Fr)

end Midfall.Halo2
