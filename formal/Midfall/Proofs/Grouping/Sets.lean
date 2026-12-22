import Midfall.Proofs.Grouping.Model
import Midfall.Proofs.Planned

/-!
# Midfall.Proofs.Grouping.Sets: the point sets of a plan are the groups of its queries

## Purpose
The planner obtains its point sets by running the grouping of the Reference on model queries at the
challenge 1, and by translating the points back to rotations. This file says for an accepted key
what they are: the groups of the plan's list of queries, in the order of `buildQ`. Layer: all.

## Main definitions
None.

## Main statements
* `Checked.sets_eq`: **the sets of the plan are the groups of its queries.**
* `Checked.sep`: at a challenge that is not 0, different rotations are different points.
* `Checked.queries_nodup`: no polynomial is opened twice at a rotation.
* `Checked.mem_queries`, `.set_of_mem`: a polynomial and a rotation are in one set exactly when
  the plan has the query. `Checked.nonempty`: no set is empty. `Checked.rots_nodup`: a set has no
  rotation twice.

## Proof strategy
`pointSets_eq` with the two checks of the planner: the domain has a root of unity of order `2^k`,
and the rotations differ modulo `2^k`. So different rotations are different points at 1
(`rotPoint_inj`).

## Assumptions
None beyond `Checked`.

## Not covered
The queries of the verifier: `Algebra/Stages/OpeningRef/Groups.lean`.

## References
`Midfall/Gen/Plan/Opening.lean` (`pointSets`), `Midfall/Gen/Plan/Protocol.lean` (`rotationsDiffer`).
-/

set_option autoImplicit false

namespace Midfall.Proofs

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Gen Grouping

variable {I : GenInput} {z : QuotientSizes} {p : Plan}

/-- The rotations of a plan are those of its queries. -/
theorem mem_rotations {P : ProtocolPlan} {i : ℤ} :
    i ∈ P.rotations ↔ ∃ e ∈ P.queries, e.2 = i := by
  unfold ProtocolPlan.rotations
  rw [List.mem_eraseDups, List.mem_map]

/-- The queries of a plan are the key's. -/
theorem Checked.queries (h : Checked I z p) : p.protocol.queries =
    shapeNames (Schedule.queryShape I.vk (Features.of I.render)) := by rw [h.protocol]; rfl

/-- **Different rotations of a plan have different points at the challenge 1.** -/
theorem Checked.inj (h : Checked I z p) : ∀ i ∈ p.protocol.rotations,
    ∀ j ∈ p.protocol.rotations, rotPoint I.vk 1 i = rotPoint I.vk 1 j → i = j :=
  fun _ hi _ hj e => List.inj_on_of_nodup_map h.rotations hi hj (rotPoint_inj h.domain e)

/-- The same for the queries. -/
theorem Checked.sep_one (h : Checked I z p) : Sep (rotPoint I.vk 1) p.protocol.queries :=
  fun a ha b hb e =>
    h.inj _ (mem_rotations.mpr ⟨a, ha, rfl⟩) _ (mem_rotations.mpr ⟨b, hb, rfl⟩) e

/-- For a challenge other than 0 different rotations have different points. -/
theorem Checked.sep (h : Checked I z p) {x : Fr r} (hx : x ≠ 0) :
    Sep (rotPoint I.vk x) p.protocol.queries := by
  intro a ha b hb e
  rw [rotPoint_mul, rotPoint_mul I.vk x b.2] at e
  exact h.sep_one a ha b hb (mul_left_cancel₀ hx e)

/-- **No polynomial of a plan is opened twice at one rotation.** -/
theorem Checked.queries_nodup (h : Checked I z p) : p.protocol.queries.Nodup :=
  h.queries ▸ Grouping.queries_nodup h.sets

/-- **The point sets of a plan are the groups of its queries.** -/
theorem Checked.sets_eq (h : Checked I z p) : p.sets = groupSets p.protocol.queries := by
  have hs := h.sets
  rw [pointSets_eq (fun q hq => mem_rotations.mpr ⟨(q.1, q.2.int), by
      rw [h.queries]; exact List.mem_map_of_mem hq, rfl⟩) h.inj,
    ite_eq_left (h.queries ▸ h.queries_nodup), ← h.queries] at hs
  exact (Except.ok.inj hs).symm

/-- **A polynomial of a point set is opened at every rotation of the set.** -/
theorem Checked.mem_queries (h : Checked I z p) {S : PointSet} (hS : S ∈ p.sets)
    {c : Option CommitSlot} (hc : c ∈ S.coms) {i : ℤ} (hi : i ∈ S.rots) :
    (c, i) ∈ p.protocol.queries := by
  rw [h.sets_eq] at hS
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hS
  exact mem_of_group hc hi

/-- Every query is in a point set. -/
theorem Checked.set_of_mem (h : Checked I z p) {e : Option CommitSlot × ℤ}
    (he : e ∈ p.protocol.queries) : ∃ S ∈ p.sets, e.1 ∈ S.coms ∧ e.2 ∈ S.rots := by
  obtain ⟨n, hn, h1, h2⟩ := group_of_mem he
  rw [h.sets_eq]
  exact ⟨_, List.mem_map_of_mem hn, h1, h2⟩

/-- **No point set of a plan is empty.** -/
theorem Checked.nonempty (h : Checked I z p) : ∀ S ∈ p.sets, S.rots ≠ [] ∧ S.coms ≠ [] := by
  intro S hS
  rw [h.sets_eq] at hS
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hS
  obtain ⟨e, -, h1, h2⟩ := group_nonempty hn
  exact ⟨List.ne_nil_of_mem h2, List.ne_nil_of_mem h1⟩

/-- The rotations of a point set are different. -/
theorem Checked.rots_nodup (h : Checked I z p) : ∀ S ∈ p.sets, S.rots.Nodup := by
  intro S hS
  rw [h.sets_eq] at hS
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hS
  obtain ⟨e, -, h1, -⟩ := group_nonempty hn
  exact (groupPoints_of_key h.queries_nodup h1).1

end Midfall.Proofs
