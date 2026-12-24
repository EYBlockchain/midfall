import MidfallSecurity.Audit.Tool
import ArkLib.OracleReduction.FiatShamir.Completeness
import ArkLib.OracleReduction.Composition.Sequential.Append.Security
import ArkLib.OracleReduction.Composition.Sequential.Append.Completeness
import ArkLib.OracleReduction.Composition.Sequential.Append.RoundByRound
import ArkLib.OracleReduction.Composition.Sequential.Append.GuardedRoundByRound
import ArkLib.OracleReduction.Composition.Sequential.GuardedRoundByRound
import ArkLib.OracleReduction.Composition.Sequential.Completeness
import ArkLib.OracleReduction.Security.UnboundedExtraction

/-!
# Audit: ArkLib's reductions: Fiat-Shamir, sequential composition, extraction

Prints, for the Fiat-Shamir theorems of ArkLib (completeness only: there is no soundness
theorem), the sequential-composition theorems for completeness, soundness, knowledge soundness
and their round-by-round forms, and the equivalence of existential knowledge soundness with
plain soundness: full name, module and line, axioms, statement. Then scans `ArkLib.OracleReduction`
for a direct `sorryAx`.

Classic file on purpose (see `Tool.lean`). Results: docs/security/research/P1-…, §3.
-/

#audit fiatShamir_perfectCompleteness fiatShamir_completeness_randomOracle
#audit append_soundness append_knowledgeSoundnessWith
#audit append_rbrSoundness_of_pure_first append_rbrKnowledgeSoundnessWith_of_guarded_first
#audit seqCompose_rbrKnowledgeSoundnessWith_of_guarded
#audit append_completeness_of_pure_verifiers append_completeness_of_prover_factorization
#audit seqCompose_completeness_of_pure
#audit knowledgeSoundness_iff_relationSoundness
#sorryScan ArkLib.OracleReduction
