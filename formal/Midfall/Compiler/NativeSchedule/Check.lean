import Midfall.Compiler.NativeSchedule.Collection
import Midfall.LoweringV3.EndToEndAlgebra

/-!
An executable certification condition for the proof layout, reusable across
quotient implementations. Its inputs are just the key and the layout that the
encoder will use. Failure rejects a generated artifact at certification time.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.NativeSchedule

open Midfall Midfall.Halo2 Midfall.LoweringV3
open Midfall.Generator (ProofCalldataLayout RepackedProofLayoutPlan)

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}

def permCount (vk : VerifyingKey (Fr p) G₁) : Nat :=
  Permutation.numChunksOf vk.cs.permutation.columns.size (vk.csDegree - 2)

def evalCount (vk : VerifyingKey (Fr p) G₁) : Nat :=
  (vk.cs.instanceQueries.toList.filter (fun q => q.1.index < 1)).length +
  vk.cs.adviceQueries.size + (vk.cs.numFixedColumns - vk.cs.numSimpleSelectors) +
  vk.permutation.commitments.size + (3 * permCount vk - 1) +
  lookupEvalCount vk.csDegree vk.cs.lookups.toList + vk.cs.trashcans.size

/-- The successful grouping count at x = 1, together with a check that
the schedule at x = 0 is rejected by the native duplicate check. -/
def pointSetCount? (vk : VerifyingKey (Fr p) G₁) : Option Nat :=
  match vk.cs.blindingFactors, chunkedOf vk.csDegree vk.cs.lookups.toList with
  | .ok bf, some chunks =>
    width? (schedule vk.domain 1
      (openings vk bf (permCount vk) (chunks.map LogupChunkedArgument.numChunks)))
  | _, _ => none

/-- Check the complete commitment prefix, the algebraic evaluations, and the
variable-size scalar block between the two final G1 openings. -/
def check (vk : VerifyingKey (Fr p) G₁) (layout : ProofCalldataLayout) : Bool :=
  let plan := RepackedProofLayoutPlan.fromProofLayout layout
  decide (parseTraceReadCount vk + readAlgebraQuotientCount Features.solidity vk =
    plan.prefixG1Count) && decide (evalCount vk = plan.numEvals) &&
    decide (pointSetCount? vk = some plan.numPointSets)

structure Counts (vk : VerifyingKey (Fr p) G₁) (plan : RepackedProofLayoutPlan) : Prop where
  commitments :
    parseTraceReadCount vk + readAlgebraQuotientCount Features.solidity vk = plan.prefixG1Count
  evals : evalCount vk = plan.numEvals
  points : pointSetCount? vk = some plan.numPointSets

theorem check_iff (vk : VerifyingKey (Fr p) G₁) (layout : ProofCalldataLayout) :
    check vk layout = true ↔ Counts vk (RepackedProofLayoutPlan.fromProofLayout layout) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩, fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem pointSetCount?_some {vk : VerifyingKey (Fr p) G₁} {w : Nat}
    (h : pointSetCount? vk = some w) :
    ∃ bf chunks, vk.cs.blindingFactors = .ok bf ∧
      chunkedOf vk.csDegree vk.cs.lookups.toList = some chunks ∧
      width? (schedule vk.domain 1
        (openings vk bf (permCount vk) (chunks.map LogupChunkedArgument.numChunks))) = some w := by
  unfold pointSetCount? at h
  split at h
  · exact ⟨_, _, ‹_›, ‹_›, h⟩
  · contradiction

#assert_axioms check_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms point_sets_width [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.NativeSchedule
