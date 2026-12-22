import Midfall.Gen.Plan.Opening
import Midfall.Proofs.Domain
import Midfall.Proofs.Grouping.Rename
import Midfall.Proofs.Planned

/-!
# Midfall.Proofs.Grouping.Model: the planner's point sets are the groups of its queries

## Purpose
The planner obtains its point sets by running the grouping of the Reference on model queries: a
commitment is only its slot, and the challenge is 1. Then it translates the points back to
rotations. This file says what it obtains, for any list of queries: the groups of the names
(polynomial, rotation), or a refusal if a query is there twice. `Coverage/` and `Algebra/` both use
it. Layer: all.

## Main definitions
* `modelQueries`: the queries on which the planner runs the grouping.
* `groupSets`: the groups of a list of names, as point sets, in the order of `buildQ`.

## Main statements
* `modelCom_beq`: on commitments of the model the verifier's comparison is equality of slots.
* `grouping_model`: the grouping of the model queries succeeds exactly without a repeated name.
* `pointSets_eq`: **the planner's point sets are the groups of its queries**, and they exist exactly
  if no query is there twice.
* `queries_nodup`: if the point sets exist, no two queries have the same polynomial and rotation.

## Proof strategy
`grouping_ok` and `grouping_err` on the model queries. Their names are the names of the plan with
the rotations replaced by points (`names_model`). At the challenge 1 different rotations are
different points (`rotPoint_inj`), so `Rename` applies and `rotationAt` gives back each rotation.

## Assumptions
None.

## Not covered
The queries of a run of the verifier: `Algebra/Stages/OpeningRef/`.

## References
`Midfall/Gen/Plan/Opening.lean` (`pointSets`, `rotationAt`), `Midfall/Gen/Plan/Schedule.lean`
(`modelQuery`, `pointSetsAt`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Grouping

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Gen (PointSet)

variable {p : ℕ} [Fact (Nat.Prime p)] {G : Type}

/-! ### The model queries and their names -/

omit [Fact (Nat.Prime p)] in
/-- The slot of a commitment of the model. -/
theorem slotOf_modelCom (s : Option CommitSlot) :
    Midfall.Gen.slotOf (Schedule.modelCom (p := p) s) = s := by cases s <;> rfl

omit [Fact (Nat.Prime p)] in
/-- **On commitments of the model the verifier's comparison is equality of slots.** -/
theorem modelCom_beq (a b : Option CommitSlot) : CommitmentReference.beq (F := Fr p)
    (Schedule.modelCom a) (Schedule.modelCom b) = decide (a = b) := by
  cases a <;> cases b <;> simp [Schedule.modelCom, CommitmentReference.beq, beq_eq_decide]

/-- The planner's queries at the challenge `x`. -/
def modelQueries (vk : VerifyingKey (Fr p) G) (qs : List Schedule.QueryShape) (x : Fr p) :
    Array (VerifierQuery (Fr p) Unit) := (qs.map (Schedule.modelQuery vk x)).toArray

/-- The names of queries: which polynomial, at which rotation. -/
abbrev shapeNames (qs : List Schedule.QueryShape) : List (Option CommitSlot × ℤ) :=
  qs.map fun s => (s.1, s.2.int)

/-- The names of the model queries: the names of the plan, with the points at `x`. -/
theorem names_model (vk : VerifyingKey (Fr p) G) (qs : List Schedule.QueryShape) (x : Fr p) :
    names Midfall.Gen.slotOf (modelQueries vk qs x).toList =
      rename (rotPoint vk x) (shapeNames qs) := by
  unfold names rename modelQueries shapeNames
  rw [List.toList_toArray, List.map_map, List.map_map]
  exact List.map_congr_left fun s _ => Prod.ext (slotOf_modelCom s.1) rfl

/-- The comparison on the model queries. -/
theorem beq_model (vk : VerifyingKey (Fr p) G) (qs : List Schedule.QueryShape) (x : Fr p) :
    ∀ a ∈ (modelQueries vk qs x).toList, ∀ b ∈ (modelQueries vk qs x).toList,
      CommitmentReference.beq a.commitment b.commitment =
        decide (Midfall.Gen.slotOf a.commitment = Midfall.Gen.slotOf b.commitment) := by
  intro a ha b hb
  unfold modelQueries at ha hb
  rw [List.toList_toArray] at ha hb
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp ha
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hb
  show CommitmentReference.beq (Schedule.modelCom s.1) (Schedule.modelCom t.1) =
    decide (Midfall.Gen.slotOf (Schedule.modelCom s.1) = Midfall.Gen.slotOf (Schedule.modelCom t.1))
  rw [modelCom_beq, slotOf_modelCom, slotOf_modelCom]

/-- **The grouping of the model queries** at the challenge `x`: with different names the result is
    `IsGrouping`, and a repeated name is refused. -/
theorem grouping_model (vk : VerifyingKey (Fr p) G) (qs : List Schedule.QueryShape) (x : Fr p) :
    ((rename (rotPoint vk x) (shapeNames qs)).Nodup →
      ∃ cm ps, constructIntermediateSets CommitmentReference.beq
          (qs.map (Schedule.modelQuery vk x)).toArray = .ok (cm, ps) ∧
        IsGrouping Midfall.Gen.slotOf (modelQueries vk qs x).toList cm ps) ∧
    (¬ (rename (rotPoint vk x) (shapeNames qs)).Nodup →
      ∃ e, constructIntermediateSets CommitmentReference.beq
        (qs.map (Schedule.modelQuery vk x)).toArray = .error e) := by
  rw [← names_model]
  exact ⟨grouping_ok (beq_model vk qs x), grouping_err (beq_model vk qs x)⟩

/-- **The number of point sets at `x`** is the number of groups, if no commitment is opened twice at
    a point there. -/
theorem pointSetsAt_sets (vk : VerifyingKey (Fr p) G) (F : Features) (x : Fr p)
    (h : (rename (rotPoint vk x) (shapeNames (Schedule.queryShape vk F))).Nodup) :
    Schedule.pointSetsAt vk F x =
      some (sets (rename (rotPoint vk x) (shapeNames (Schedule.queryShape vk F)))).length := by
  obtain ⟨cm, ps, h1, h2⟩ := (grouping_model vk _ x).1 h
  unfold Schedule.pointSetsAt
  rw [h1, ← names_model, ← h2.size_eq]

/-- If the grouping at `x` succeeds, no commitment is opened twice at a point there. -/
theorem nodup_of_pointSetsAt {vk : VerifyingKey (Fr p) G} {F : Features} {x : Fr p}
    (h : Schedule.pointSetsAt vk F x ≠ none) :
    (rename (rotPoint vk x) (shapeNames (Schedule.queryShape vk F))).Nodup := by
  by_contra hn
  obtain ⟨e, he⟩ := (grouping_model vk _ x).2 hn
  exact h (by unfold Schedule.pointSetsAt; rw [he])

/-! ### The point sets -/

/-- **The groups of a list of names as point sets**, in the order of `buildQ`. -/
def groupSets (Q : List (Option CommitSlot × ℤ)) : List PointSet :=
  (order Q).map fun i => { rots := groupPoints Q i, coms := groupKeys Q i }

/-- The rotation of a point at the challenge 1. -/
theorem rotationAt_eq {vk : VerifyingKey (Fr p) G} {rots : List ℤ}
    (hr : ∀ i ∈ rots, ∀ j ∈ rots, rotPoint vk 1 i = rotPoint vk 1 j → i = j) {i : ℤ}
    (hi : i ∈ rots) : Midfall.Gen.rotationAt vk rots (rotPoint vk 1 i) = i := by
  unfold Midfall.Gen.rotationAt
  cases h : rots.find? fun j => decide (vk.domain.rotateOmega 1 (.value j) = rotPoint vk 1 i) with
  | none =>
    exact absurd (decide_eq_true (rfl : rotPoint vk 1 i = _)) (List.find?_eq_none.mp h i hi)
  | some j =>
    have h1 := List.find?_some h
    exact hr j (List.mem_of_find?_eq_some h) i hi (of_decide_eq_true h1)

/-- **The planner's point sets are the groups of its queries.** Hypotheses: `hq`, the rotations of
    the queries are in the list `rots`; `hr`, different ones of the list have different points at
    the challenge 1. Then `pointSets` succeeds exactly without a repeated query. -/
theorem pointSets_eq {vk : VerifyingKey (Fr p) G} {rots : List ℤ} {qs : List Schedule.QueryShape}
    (hq : ∀ q ∈ qs, q.2.int ∈ rots)
    (hr : ∀ i ∈ rots, ∀ j ∈ rots, rotPoint vk 1 i = rotPoint vk 1 j → i = j) :
    Midfall.Gen.pointSets vk rots qs =
      if (shapeNames qs).Nodup then .ok (groupSets (shapeNames qs))
      else .error .duplicateQuery := by
  have hm : ∀ e ∈ shapeNames qs, e.2 ∈ rots := fun e he => by
    obtain ⟨q, h, rfl⟩ := List.mem_map.mp he
    exact hq q h
  have hs : Sep (rotPoint vk 1) (shapeNames qs) :=
    fun a ha b hb e => hr _ (hm a ha) _ (hm b hb) e
  unfold Midfall.Gen.pointSets
  split_ifs with hn
  · obtain ⟨cm, ps, h1, h2⟩ := (grouping_model vk qs 1).1 (rename_nodup hs hn)
    rw [h1]
    dsimp only
    rw [h2.order_eq, names_model, order_rename hs]
    refine congrArg Except.ok (List.map_congr_left fun i _ => ?_)
    rw [h2.getD, h2.keys_eq, names_model, groupKeys_rename hs, groupPoints_rename hs,
      List.toList_toArray, List.map_map]
    refine congrArg (PointSet.mk · _) ?_
    conv_rhs => rw [← List.map_id (groupPoints (shapeNames qs) i)]
    refine List.map_congr_left fun j hj => ?_
    unfold groupPoints at hj
    obtain ⟨n, -, hn⟩ := List.mem_filterMap.mp hj
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (mem_firsts.mp (List.mem_of_getElem? hn))
    exact rotationAt_eq hr (hm e he)
  · obtain ⟨e, he⟩ := (grouping_model vk qs 1).2 fun h => hn (List.Nodup.of_map _ h)
    rw [he]

/-- **If the point sets exist, no polynomial is queried twice at one rotation.** -/
theorem queries_nodup {vk : VerifyingKey (Fr p) G} {rots : List ℤ}
    {qs : List Schedule.QueryShape} {S : List PointSet}
    (h : Midfall.Gen.pointSets vk rots qs = .ok S) : (shapeNames qs).Nodup := by
  by_contra hn
  obtain ⟨e, he⟩ := (grouping_model vk qs 1).2 fun h => hn (List.Nodup.of_map _ h)
  unfold Midfall.Gen.pointSets at h
  rw [he] at h
  cases h

end Midfall.Proofs.Grouping
