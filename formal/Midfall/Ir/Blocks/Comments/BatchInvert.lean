import Midfall.Ir.PCode

/-!
# Midfall.Ir.Blocks.Comments.BatchInvert: the comments printed in `batch_invert`

## Purpose
The comment lines that `Midfall.Ir.Blocks.BatchInvert` prints before and inside the helper
`batch_invert`, kept as data so that the builder reads as code. Each definition is the list of
lines printed before the function or one statement; its docstring says which and where it is in the
deployed contract. They are `abbrev`s, so that `simp` sees through them in the proofs about the
printed text, as it did when the lines were written in the builder. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `helper`: before the function.
* `range`, `empty`, `single`, `forward`, `zeroProduct`, `invertTotal`, `backward`: before the
  steps of its body.

## Main statements
None (data only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
Template `proofs/solidity-verifier/templates/partials/verifier/AssemblyHelpers.yul`. The line
numbers are those of the deployed `Halo2VerifierFee12345B8.sol` (deployed lines 427–525).
-/
set_option autoImplicit false

namespace Midfall.Ir.Comments.BatchInvert

/-- Before `function batch_invert`: the comment on the curve helpers, which the template prints
    first, then the function's own (deployed lines 427–442). -/
abbrev helper : List Trivia :=
  [c' "---------- EC primitives (EIP-2537 wrappers) ----------", c' "",
   c' "These mirror the BN254 helpers but operate on 4-word G1",
   c' "points. They use planned memory windows above Solidity's",
   c' "reserved prefix; the streaming transcript buffer is no longer",
   c' "needed once all challenges are squeezed.", .blank,
   c' "Invert a contiguous run of Fr words in-place using Montgomery's",
   c' "batch inversion trick:", c' "  1. write prefix products to scratch;",
   c' "  2. invert the total product once with modexp;",
   c' "  3. walk backward to recover each individual inverse.", c' "",
   c' "The function returns a boolean instead of reverting so callers",
   c' "can combine it with other `success` plumbing until a section",
   c' "boundary decides whether to fail closed."]

/-- Before the test that the range is forward (deployed lines 446–447). -/
abbrev range : List Trivia :=
  [c' "Memory ranges must be forward and word-aligned by",
   c' "construction; a reversed range is always a codegen error."]

/-- Before the test of an empty batch (deployed line 454). -/
abbrev empty : List Trivia :=
  [c' "Empty batch is valid and leaves memory untouched."]

/-- Before the path for one input (deployed lines 456–458). -/
abbrev single : List Trivia :=
  [.blank, c' "Fast path for a single denominator: avoid prefix scratch and",
   c' "just run one modexp inverse in place."]

/-- Before `let gp_mptr`, the start of the forward pass (deployed lines 478–480). -/
abbrev forward : List Trivia :=
  [.blank, c' "Forward pass: scratch stores prefix products up to, but not",
   c' "including, the final element. `gp` becomes the total product."]

/-- Before the test that the total product is not zero (deployed lines 491–492). -/
abbrev zeroProduct : List Trivia :=
  [c' "A zero total product means at least one denominator was",
   c' "zero, so no batch inverse exists."]

/-- Before the `modexp` frame of the total product (deployed lines 497–498). -/
abbrev invertTotal : List Trivia :=
  [.blank, c' "Invert the total product once."]

/-- Before `let first_mptr`, the start of the backward pass (deployed lines 508–510). -/
abbrev backward : List Trivia :=
  [.blank, c' "Backward pass: derive each inverse from the inverted total",
   c' "product and the saved prefix products."]

end Midfall.Ir.Comments.BatchInvert
