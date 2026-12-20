import Midfall.Compiler.NativeSchedule.Openings

/-! Native permutation, logup and trash argument openings. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.NativeSchedule
open Midfall Midfall.Halo2 Midfall.LoweringV3

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}

theorem permutation_slots (d : EvaluationDomain (Fr p)) (x : Fr p)
    (ev : Permutation.Evaluated (Fr p) G₁) (bf : Nat)
    {out : Array (VerifierQuery (Fr p) G₁)}
    (h : ev.queries d bf x 0 = .ok out) :
    out.toList.map entry = (permSlots ev.sets.size bf).map (openAt d x) := by
  unfold Permutation.Evaluated.queries at h
  obtain ⟨head, hhead, h1⟩ := except_bind_ok h
  obtain ⟨tail, htail, h2⟩ := except_bind_ok h1
  cases h2
  rw [Array.toList_append, List.map_append, permSlots, List.map_append]
  congr 1
  · rw [← zip_range_flatMap ev.sets.size ev.sets.toList _ (by simp)]
    refine project_flatMapM _ _ _ hhead ?_
    intro z ys hy
    obtain ⟨c, _, h3⟩ := except_bind_ok hy
    obtain ⟨c', _, h4⟩ := except_bind_ok h3
    cases h4
    simp only [List.map_cons, List.map_nil, openAt_cur]
    rfl
  · refine project_flatMapM _ _ _ htail ?_
    intro i ys hy
    obtain ⟨set, _, h3⟩ := except_bind_ok hy
    obtain ⟨c, _, h4⟩ := except_bind_ok h3
    cases hv : set.permutationProductLastEval <;> rw [hv] at h4 <;> cases h4
    simp only [List.map_singleton, entry, key, openAt, VerifierQuery.new]

theorem sigma_slots (d : EvaluationDomain (Fr p)) (x : Fr p)
    (vkey : Permutation.VerifyingKey G₁) (common : Permutation.CommonEvaluated (Fr p))
    (h : common.permutationEvals.size = vkey.commitments.size) :
    (common.queries vkey x).toList.map entry =
      (sigmaSlots vkey.commitments.size).map (openAt d x) := by
  let pairs := List.zip vkey.commitments.toList common.permutationEvals.toList
  have hp : pairs.length = vkey.commitments.size := by simp [pairs, h]
  unfold Permutation.CommonEvaluated.queries sigmaSlots
  dsimp only
  rw [← hp, ← zip_range_map pairs.length pairs _ le_rfl, List.map_map, List.map_map]
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply, openAt_cur]
  rfl

theorem lookup_row_slots (d : EvaluationDomain (Fr p)) (x : Fr p)
    (i : Nat) (ev : Logup.Evaluated (Fr p) G₁)
    (h : ev.evaluated.helperEvals.size = ev.committed.helperPolys.size) :
    (ev.queries d x 0 i).toList.map entry =
      (lookupRow i ev.committed.helperPolys.size).map (openAt d x) := by
  let pairs := List.zip ev.committed.helperPolys.toList ev.evaluated.helperEvals.toList
  have hp : ev.committed.helperPolys.size ≤ pairs.length := by simp [pairs, h]
  unfold Logup.Evaluated.queries lookupRow
  dsimp only
  rw [← zip_range_map ev.committed.helperPolys.size pairs _ hp]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, openAt_cur]
  congr 2
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply, openAt_cur]
  rfl

def helperCounts (le : Array (Logup.Evaluated (Fr p) G₁)) : List Nat :=
  le.toList.map fun ev => ev.committed.helperPolys.size

theorem lookup_slots (d : EvaluationDomain (Fr p)) (x : Fr p)
    (le : Array (Logup.Evaluated (Fr p) G₁))
    (h : ∀ ev ∈ le.toList, ev.evaluated.helperEvals.size = ev.committed.helperPolys.size) :
    ((List.zip (List.range le.size) le.toList).flatMap
      (fun (i, ev) => (ev.queries d x 0 i).toList)).map entry =
      (lookupSlots (helperCounts le)).map (openAt d x) := by
  simp only [lookupSlots, helperCounts, List.length_map, Array.length_toList,
    List.zip_map_right, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro z hz
  exact lookup_row_slots d x z.1 z.2 (h z.2 (List.of_mem_zip hz).2)

theorem trash_slots (d : EvaluationDomain (Fr p)) (x : Fr p)
    (te : Array (Trash.Evaluated (Fr p) G₁)) :
    ((List.zip (List.range te.size) te.toList).flatMap
      (fun (i, ev) => (ev.queries x 0 i).toList)).map entry =
      (trashSlots te.size).map (openAt d x) := by
  unfold trashSlots
  rw [← zip_range_flatMap te.size te.toList _ (by simp)]
  rw [List.map_flatMap, List.map_flatMap]
  apply List.flatMap_congr
  intro z _
  rw [List.map_singleton, openAt_cur]
  rfl

end Midfall.CheckedGenerator.NativeSchedule
