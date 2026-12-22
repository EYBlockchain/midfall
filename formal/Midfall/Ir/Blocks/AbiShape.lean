import Midfall.Ir.Blocks.VkLoad

/-!
# Midfall.Ir.Blocks.AbiShape: when the generated calldata checks cover solc's

## Purpose
solc's argument decoder runs before the generated code. The generated code makes its own checks of
the calldata, at positions its plan fixes. This file states two conditions, decided by evaluation,
under which the generated checks are at least as strong as solc's
(`Midfall.Proofs.Lowering.decoder_of_shape`). Layer: the annotated code (SPEC §3).

## Main definitions
* `ACode.straight`: a statement that ends normally or rejects: a `let`, an assignment, a copy of
  the key's code, or a guard whose body is `revert(0, 0)`.
* `VkLoadPlan.AbiOk`: the plan's calldata positions are the ones of the canonical encoding, and the
  calldata is shorter than `2^64` bytes.

## Main statements
None.

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
Any other encoding than the canonical one of `verifyProof(bytes, uint256[])`: the generated code
refuses the others, although solc's decoder accepts some of them.

## References
SPEC §12. `templates/partials/verifier/VkLoading.yul:102-112` (the checks); Rust:
`artifacts.rs:252-254` (the calldata positions).
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- **A statement that ends normally or rejects**, whatever the variables and the store: a `let`,
    an assignment, a copy of the key's code, or a guard whose body is `revert(0, 0)`. Such a
    statement cannot return, so code after it is reached unless the whole rejects. Used for what
    stands before the calldata checks in the main block. -/
def ACode.straight : ACode → Bool
  | .letE _ _ | .assign _ _ | .codeCopy _ _ _ | .ifNZ _ [.revert0] => true
  | _ => false

/-- **The plan's calldata positions are those of the canonical encoding** of
    `verifyProof(bytes, uint256[])`: the proof's length at `0x44`, right after the selector and the
    two head words; the number of public inputs right after the proof; the public inputs after it.
    And the calldata is shorter than `2^64` bytes (the decoder refuses longer arguments). A
    condition on numbers, decided by evaluation. -/
def VkLoadPlan.AbiOk (P : VkLoadPlan) : Prop :=
  P.proofLenC = 0x44 ∧ P.numInstanceC = 0x64 + P.proofLen ∧ P.instanceC = 0x84 + P.proofLen ∧
    0x84 + P.proofLen + 32 * P.numInstances < 2 ^ 64

instance (P : VkLoadPlan) : Decidable P.AbiOk := by unfold VkLoadPlan.AbiOk; infer_instance

end Midfall.Ir
