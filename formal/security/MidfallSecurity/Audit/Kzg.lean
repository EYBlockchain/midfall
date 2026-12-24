import MidfallSecurity.Audit.Tool
import ArkLib.Commitments.Functional.KZG.Correctness
import ArkLib.Commitments.Functional.KZG.Binding
import ArkLib.Commitments.Functional.KZG.FunctionBinding.Basic
import ArkLib.AGM.Basic

/-!
# Audit: ArkLib's KZG and its group-model stub

Prints, for ArkLib's KZG correctness, evaluation-binding and function-binding theorems, the two
lemmas that refute the hardness assumptions over all adversaries, and the declarations of
`ArkLib.AGM.Basic`: full name, module and line, axioms, statement. Then scans
`ArkLib.Commitments` and `ArkLib.AGM` for a direct `sorryAx`.

Classic file on purpose (see `Tool.lean`). Results: docs/security/research/P1-…, §3.
-/

#audit KZG.correctness CommitmentScheme.correctness perfectCorrectness_of_opening_perfectCompleteness
#audit commit_eq verify_opening_equation
#audit binding_reduces_to_tSdh binding function_binding_reduces_to_arsdh function_binding
#audit not_tSdhAssumption_univ not_arsdhAssumption_univ tSdhAssumption arsdhAssumption
#audit GroupRepresentation pow_val_add
#audit kzg verifyOpening
#sorryScan ArkLib.Commitments ArkLib.AGM
