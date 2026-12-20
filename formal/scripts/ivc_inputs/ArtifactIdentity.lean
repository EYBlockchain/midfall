import Midfall.Compiler.Decider.Certificate

/-! File identity for the historical IVC snapshot.

The three files under fixtures/conformance/ivc are the tracked Rust export.
The original Lean renderer reproduced these same bytes during the comparison.
This proof compares the stored files with the historical dump. It makes no
claim about how the files were generated or whether the verifier is correct.
-/
namespace IvcArtifactIdentity
open Midfall.CheckedGenerator
def rust : Decider.Files := .triple
  (include_str "../../../proofs/solidity-verifier/target/ivc-keccak-solidity-dump/Halo2Verifier.sol").toUTF8
  (include_str "../../../proofs/solidity-verifier/target/ivc-keccak-solidity-dump/Halo2VerifyingKey.sol").toUTF8
  (include_str "../../../proofs/solidity-verifier/target/ivc-keccak-solidity-dump/Halo2QuotientEvaluator.sol").toUTF8

def snapshot : Decider.Files := .triple
  (include_str "../../fixtures/conformance/ivc/Halo2Verifier.sol").toUTF8
  (include_str "../../fixtures/conformance/ivc/Halo2VerifyingKey.sol").toUTF8
  (include_str "../../fixtures/conformance/ivc/Halo2QuotientEvaluator.sol").toUTF8

theorem identical : snapshot = rust := by rfl

theorem transfer (P : Decider.Files → Prop) : P snapshot ↔ P rust := by rw [identical]

#assert_axioms identical [] native []
#assert_axioms transfer [] native []

end IvcArtifactIdentity
