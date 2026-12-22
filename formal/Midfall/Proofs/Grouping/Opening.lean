import Midfall.Gen.Plan.Blocks
import Midfall.Proofs.Grouping.Sets

/-!
# Midfall.Proofs.Grouping.Opening: the planned schedule of the opening is well formed

## Purpose
The code of the multi-open is built from a schedule (`OpeningSchedule`), and all statements on this
code ask that the schedule passes the test `OpeningSchedule.wf`: there is a point set, no set is
empty, and the three tables fit in their windows. This file proves it for every accepted key.
Layer: all.

## Main definitions
None.

## Main statements
* `openingWf_iff`: the test, read as a proposition.
* `distinctRots_spec`: the sorted rotations of a schedule are increasing, and are the rotations of
  its sets.
* `Checked.opening_wf`: **the schedule of an accepted key passes the test.** This is also the test
  of the last stage of the generator (`recordsAgree`).

## Proof strategy
The sets are the groups of the plan's queries, so none is empty (`Checked.nonempty`). The three
bounds are the planner's test of the windows: the schedule's numbers are the planner's, except the
number of its rotations, which are some of those of the queries.

## Assumptions
None beyond `Checked`.

## Not covered
The addresses of the schedule: `Coverage/Sections/Opening/OfPlan.lean`.

## References
`Midfall/Gen/Plan/Opening.lean` (`windowNeeds`), `Midfall/Ir/Blocks/Opening/Plan.lean` (`wf`).
-/

set_option autoImplicit false

namespace Midfall.Proofs

open Midfall Midfall.Halo2 Midfall.Spec Midfall.Reference Midfall.Ir
open Midfall.Gen (Plan QuotientSizes)

/-- **The test of a schedule, read**: there is a point set; each has a rotation, a commitment, and
    one evaluation per rotation for each commitment; the three windows are large enough. -/
theorem openingWf_iff (S : OpeningSchedule) : S.wf = true ↔ S.sets ≠ [] ∧
    (∀ P ∈ S.sets, P.rots ≠ [] ∧ P.coms ≠ [] ∧ ∀ c ∈ P.coms, c.evals.length = P.rots.length) ∧
    S.distinctRots.length ≤ 28 ∧ S.x1Count ≤ 65 ∧ S.evalOff S.sets.length ≤ 56 := by
  simp [OpeningSchedule.wf, and_assoc]

/-! ### The distinct rotations -/

/-- Putting a rotation into an increasing list keeps it increasing and adds that one element. -/
theorem insertRot_spec (r : ℤ) : ∀ l : List ℤ, l.Pairwise (· < ·) →
    (OpeningSchedule.insertRot r l).Pairwise (· < ·) ∧
      ∀ x, x ∈ OpeningSchedule.insertRot r l ↔ x = r ∨ x ∈ l
  | [], _ => by simp [OpeningSchedule.insertRot]
  | q :: qs, h => by
      obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp h
      obtain ⟨ih₁, ih₂⟩ := insertRot_spec r qs h₂
      unfold OpeningSchedule.insertRot
      split
      · rename_i hlt
        refine ⟨List.pairwise_cons.mpr ⟨fun x hx => ?_, h⟩, by simp⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hlt
        · exact hlt.trans (h₁ x hx)
      · split
        · rename_i he; subst he
          exact ⟨h, by simp⟩
        · refine ⟨List.pairwise_cons.mpr ⟨fun x hx => ?_, ih₁⟩, fun x => ?_⟩
          · rcases (ih₂ x).mp hx with rfl | hx
            · omega
            · exact h₁ x hx
          · rw [List.mem_cons, ih₂, List.mem_cons]; tauto

/-- **The distinct rotations are increasing**, so none occurs twice, and they are the rotations of
    the sets. -/
theorem distinctRots_spec (S : OpeningSchedule) : S.distinctRots.Pairwise (· < ·) ∧
    ∀ x, x ∈ S.distinctRots ↔ ∃ P ∈ S.sets, x ∈ P.rots := by
  simp only [← List.mem_flatMap]
  unfold OpeningSchedule.distinctRots
  generalize S.sets.flatMap OpeningSet.rots = l
  induction l with
  | nil => simp
  | cons r l ih =>
      obtain ⟨h₁, h₂⟩ := insertRot_spec r _ ih.1
      refine ⟨h₁, fun x => ?_⟩
      rw [List.foldr_cons, h₂, ih.2, List.mem_cons]

/-! ### The schedule of a plan -/

/-- **The schedule of an accepted key is well formed.** -/
theorem Checked.opening_wf {I : GenInput} {z : QuotientSizes} {p : Plan} (h : Checked I z p) :
    p.opening.wf = true := by
  have hw := h.room
  simp only [Gen.windowNeeds, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at hw
  obtain ⟨w1, w2, w3⟩ := hw
  refine (openingWf_iff _).mpr ⟨fun he => ?_, fun P hP => ?_, ?_, ?_, ?_⟩
  · obtain ⟨S, hS, -⟩ := h.set_of_mem (e := (none, 0)) (by
      rw [h.queries]
      exact List.mem_map.mpr ⟨(none, .cur), by simp [Schedule.queryShape], rfl⟩)
    exact List.ne_nil_of_mem hS (List.map_eq_nil_iff.mp he)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hP
    obtain ⟨h1, h2⟩ := h.nonempty s hs
    refine ⟨h1, fun he => h2 (List.map_eq_nil_iff.mp he), fun c hc => ?_⟩
    obtain ⟨c', -, rfl⟩ := List.mem_map.mp hc
    simp
  · obtain ⟨g1, g2⟩ := distinctRots_spec p.opening
    refine (List.subperm_of_subset (g1.imp fun h => ne_of_lt h) fun i hi => ?_).length_le.trans w1
    obtain ⟨P, hP, hi⟩ := (g2 i).mp hi
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hP
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (h.nonempty S hS).2
    exact mem_rotations.mpr ⟨_, h.mem_queries hS hc hi, rfl⟩
  · refine Nat.le_trans (Nat.le_of_eq ?_) w2
    simp only [OpeningSchedule.x1Count, Plan.opening, List.map_map]
    congr 2
    funext s; simp
  · refine Nat.le_trans (Nat.le_of_eq ?_) w3
    simp only [OpeningSchedule.evalOff, Plan.opening, List.take_length, List.map_map]
    rfl

end Midfall.Proofs
