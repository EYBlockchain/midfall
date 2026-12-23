import Midfall.Ir.PCode

/-!
# Midfall.Ir.Blocks.Comments.Final: the comment printed in the return block

## Purpose
The comment lines that `Midfall.Ir.Blocks.Final` prints, kept as data so that the builder reads as
code. Its docstring says where it is in the deployed contract. It is an `abbrev`, so that `simp`
sees through it in the proofs about the printed text, as it did when the lines were written in the
builder. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `success`: before the store of the result.

## Main statements
None (data only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
The line numbers are those of the deployed `Halo2VerifierFee12345B8.sol` (deployed lines
3489–3492).
-/
set_option autoImplicit false

namespace Midfall.Ir.Comments.Final

/-- Before `mstore(RETURN_MPTR, 1)` (deployed lines 3489–3490). -/
abbrev success : List Trivia :=
  [c' "Success path is terminal. Invalid inputs have already reverted,",
   c' "so the Solidity ABI observes `true`."]

end Midfall.Ir.Comments.Final
