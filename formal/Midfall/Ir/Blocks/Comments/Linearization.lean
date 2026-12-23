import Midfall.Ir.Blocks.Comments.Helpers

/-!
# Midfall.Ir.Blocks.Comments.Linearization: the comments printed in the linearization block

## Purpose
The comment lines that `Midfall.Ir.Blocks.Linearization` prints, kept as data so that the builder
reads as code. Each definition is the list of lines printed before one statement; its docstring
says which and where it is in the deployed contract. They are `abbrev`s, so that `simp` sees
through them in the proofs about the printed text, as it did when the lines were written in the
builder. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `banner`: before the block.
* `squaring`, `payload`: inside it.

## Main statements
None (data only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
Template lines 55–95 of the linearization partial. The line numbers are those of the deployed
`Halo2VerifierFee12345B8.sol` (deployed lines 2743–2783).
-/
set_option autoImplicit false

namespace Midfall.Ir.Comments.Linearization

/-- The banner before the block (template lines 55–71; deployed lines 2743–2759). -/
abbrev banner : List Trivia :=
  [.blank,
   c' bar,
   c' "Prepare linearization scalars for the final PCS MSM.",
   c' "",
   c' "The linearized commitment is",
   c' "  (1 - x^n) * Σ_i x_split^i * Q_i",
   c' "+ Σ_j sel_acc_j * S_j_com,",
   c' "where x_split = x^(n-1). Instead of materializing that point",
   c' "with a standalone G1MSM here, PCS block 5 expands the",
   c' "linearized commitment into its quotient and selector",
   c' "pairs inside the already-fused final MSM.",
   c' "",
   c' "QUOTIENT_MPTR is no longer a G1 point in this path. Its first",
   c' "two words carry:",
   c' "  word 0: x_split",
   c' "  word 1: one_minus_x_n",
   c' bar]

/-- Before `let x_pow_2i`, the start of the squaring walk (deployed lines 2763–2765). -/
abbrev squaring : List Trivia :=
  [c' "Compute both x^n and x^(n-1) with the same squaring walk:",
   c' "x_pow_2i tracks x^(2^i), while x_pow_2i_minus1 tracks",
   c' "x^(2^i - 1)."]

/-- Before the store of `x_split` at `QUOTIENT_MPTR` (deployed lines 2778–2780). -/
abbrev payload : List Trivia :=
  [.blank,
   c' "PCS block 5 interprets this 2-word payload as scalar",
   c' "metadata, not as a materialized G1 point."]

end Midfall.Ir.Comments.Linearization
