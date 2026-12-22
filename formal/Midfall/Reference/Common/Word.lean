import Mathlib.Data.BitVec

/-!
# Midfall.Reference.Common.Word: the 256-bit word

## Purpose
Names the 256-bit word as a bit vector. Layer: Reference (shared helpers). Imported by
`Midfall/Reference/Calldata/Layout.lean`, which does not use the name at present.

## Main definitions
* `Midfall.Word`: a 256-bit bit vector, the EVM word size.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
docs/port-audit.md, review table "Common/" (`Word`: no Rust counterpart).
-/

/-- A 256-bit word, the size of an EVM stack word and of one calldata slot. -/
abbrev Midfall.Word := BitVec 256
