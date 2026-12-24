import MidfallSecurity.Audit.Tool
import ArkLib.ProofSystem.Sumcheck.Spec.General
import VCVio.CryptoFoundations.FiatShamir.Sigma.Fork

/-!
# Audit: ArkLib's sum-check soundness and VCVio's forking bound for Fiat-Shamir of Σ-protocols

The two candidates whose import closure is the largest, kept in a file of their own so that the
other audit files do not wait for them. Prints: full name, module and line, axioms, statement.

Classic file on purpose (see `Tool.lean`). Results: docs/security/research/P1-…, §3.
-/

#audit oracleVerifier_rbrKnowledgeSoundness oracleVerifier_knowledgeSoundness
#audit replayForkingBound
#sorryScan ArkLib.ProofSystem VCVio.CryptoFoundations
