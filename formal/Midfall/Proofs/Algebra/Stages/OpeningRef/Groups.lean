import Midfall.Proofs.Algebra.Stages.OpeningGroups
import Midfall.Proofs.Grouping.Sets

/-!
# Midfall.Proofs.Algebra.Stages.OpeningRef.Groups: the queries, and the challenge 0

## Purpose
Two things are left before the grouping of the verifier can be compared with the plan. First, the
challenge 0: there all rotations are one point, and the groups are the plan's only if the plan has a
single rotation. Second, the verifier's queries: their names, values and comparison, from the
matching with the plan (`QueriesMatch`). Layer: algebra (SPEC §10), part 2, group V6 of
docs/STAGES.md.

## Main definitions
None.

## Main statements
* `Checked.sep_of_sets`: **if the points of each set of the plan are different at `x`, then
  different rotations are different points**, also at `x = 0`.
* `matchList`, `query_of_plan`, `refValue_query`: names, evaluations and values of the verifier's
  queries are those of the plan.
* `kzg_beq`: the comparison of commitments in the Rust code is the equality of names.

## Proof strategy
For `x ≠ 0` the first is `Checked.sep`. For `x = 0` all points of a set are equal, so every set
has one rotation. The planner checks that the number of groups at 0 is the number of its sets
(`PointSetsFixed`), and at 0 there is one group; so all queries are at one rotation (`sep_zero`).

## Assumptions
`QueriesMatch`: the queries of the verifier are the plan's (proved by `linearize_ok`,
`Stages/QuotientV/Linearize.lean`).

## Not covered
The grouping itself: `Found` of this folder.

## References
Rust `proofs/src/poly/query.rs:117-133` (`PartialEq`), `proofs/src/plonk/verifier.rs:576-647`;
`Midfall/Proofs/Algebra/Stages/OpeningGroups.lean` (`QueriesMatch`, `Grouped`).
-/

set_option autoImplicit false

namespace Midfall.Proofs

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Grouping
open Midfall.Gen (Plan PointSet QuotientSizes)

namespace Algebra.Stages.OpeningRef

/-! ### The challenge 0 -/

/-- A list without repetition whose elements are all equal has at most one. -/
theorem length_le_one {A : Type} {l : List A} (hn : l.Nodup) (h : ∀ a ∈ l, ∀ b ∈ l, a = b) :
    l.length ≤ 1 := by
  match l, hn, h with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: l, hn, h =>
    exact absurd (h a (by simp) b (by simp)) fun e => by simp [e] at hn

/-- Two elements of a list with at most one. -/
theorem eq_of_length_le_one {A : Type} {l : List A} (h : l.length ≤ 1) {a b : A} (ha : a ∈ l)
    (hb : b ∈ l) : a = b := by
  match l, h, ha, hb with
  | [c], _, ha, hb => rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]

end Algebra.Stages.OpeningRef

open Algebra.Stages.OpeningRef

variable {I : GenInput} {z : QuotientSizes} {p : Plan}

/-- The number of point sets of the key is the number of groups. -/
theorem Checked.count (h : Checked I z p) :
    Schedule.pointSetCount I.vk (Features.of I.render) =
      (Grouping.sets p.protocol.queries).length := by
  unfold Schedule.pointSetCount
  rw [pointSetsAt_sets, ← h.queries, sets_rename h.sep_one]
  · rfl
  · rw [← h.queries]
    exact rename_nodup h.sep_one h.queries_nodup

/-- **At the challenge 0, if every set has one rotation, there is one rotation in all.** The set
    count that the planner checked (`PointSetsFixed`) says so: at 0 all points are equal, and the
    grouping finds one set. -/
theorem Checked.sep_zero (h : Checked I z p) (hs : ∀ S ∈ p.sets, S.rots.length ≤ 1) :
    ∀ a ∈ p.protocol.queries, ∀ b ∈ p.protocol.queries, a.2 = b.2 := by
  set Q := p.protocol.queries with hQ
  have hnum : ∀ s ∈ Grouping.sets Q, s.length ≤ 1 := by
    intro s hs'
    have hi := List.idxOf_lt_length_of_mem hs'
    have h1 := hs ⟨groupPoints Q ((Grouping.sets Q).idxOf s), groupKeys Q _⟩ (by
      rw [h.sets_eq]; exact List.mem_map_of_mem (mem_order.mpr hi))
    rw [groupPoints_length,
      getD_idxOf hs'] at h1
    exact h1
  have hkey : ∀ e ∈ Q, e.1 ∈ keys Q := fun e he => mem_keys he
  have hidx : ∀ e ∈ Q, (points Q).idxOf e.2 ∈ numbers Q e.1 :=
    fun e he => mem_numbers.mpr (idxOf_mem_rowOf.mpr he)
  have hpt : ∀ a ∈ Q, ∀ b ∈ Q, numbers Q a.1 = numbers Q b.1 → a.2 = b.2 := by
    intro a ha b hb e
    exact (List.idxOf_inj (mem_points ha)).mp (eq_of_length_le_one
      (hnum _ (numbers_mem_sets (hkey a ha))) (hidx a ha) (e ▸ hidx b hb))
  -- the queries at 0
  have h0 : ∀ i, rotPoint I.vk 0 i = 0 := fun i => by rw [rotPoint_mul, zero_mul]
  set L := rename (rotPoint I.vk 0) Q with hL
  have hn : L.Nodup := h.queries_nodup.map_on fun a ha b hb e =>
    Prod.ext (Prod.mk.inj e).1 (hpt a ha b hb (congrArg _ (Prod.mk.inj e).1))
  have hLp : ∀ x ∈ points L, x = 0 := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (mem_firsts.mp hx)
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp he
    exact h0 _
  have hLl : (points L).length ≤ 1 := length_le_one (firsts_nodup _) fun a ha b hb =>
    (hLp a ha).trans (hLp b hb).symm
  have hone : ∀ s ∈ Grouping.sets L, s = [0] := by
    intro s hs'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (mem_firsts.mp hs')
    obtain ⟨e, he, rfl⟩ := of_mem_keys hk
    have h1 := mem_numbers.mpr (idxOf_mem_rowOf.mpr he)
    have h2 : ∀ n ∈ numbers L e.1, n = 0 := fun n hn => by have := lt_points hn; omega
    have h3 := length_le_one (numbers_nodup hn e.1) fun a ha b hb => (h2 a ha).trans (h2 b hb).symm
    match hh : numbers L e.1, h1, h2, h3 with
    | [n], _, h2, _ => rw [h2 n (by simp)]
  have hcount : (Grouping.sets L).length ≤ 1 :=
    length_le_one (firsts_nodup _) fun a ha b hb => (hone a ha).trans (hone b hb).symm
  have hQl : (Grouping.sets Q).length ≤ 1 := by
    have h1 := pointSetsAt_sets I.vk (Features.of I.render) 0 (by rw [← h.queries]; exact hn)
    rw [← h.queries] at h1
    rcases h.fixed with h2 | h2
    · rw [h1] at h2; cases h2
    · rw [h1, h.count] at h2
      exact Option.some.inj h2 ▸ hcount
  exact fun a ha b hb => hpt a ha b hb (eq_of_length_le_one hQl
    (numbers_mem_sets (hkey a ha)) (numbers_mem_sets (hkey b hb)))

/-- **If the points of each point set are different at `x`, then all rotations have different
    points at `x`.** For `x ≠ 0` this is always so. -/
theorem Checked.sep_of_sets (h : Checked I z p) {x : Fr r}
    (hx : ∀ S ∈ p.sets, (S.rots.map (rotPoint I.vk x)).Nodup) :
    Sep (rotPoint I.vk x) p.protocol.queries := by
  by_cases h0 : x = 0
  · subst h0
    have := h.sep_zero fun S hS => by
      have h1 := length_le_one (hx S hS) fun a ha b hb => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
        rw [rotPoint_mul, zero_mul, rotPoint_mul, zero_mul]
      rwa [List.length_map] at h1
    exact fun a ha b hb _ => this a ha b hb
  · exact h.sep h0

namespace Algebra.Stages.OpeningRef

/-! ### The Reference's queries -/

section Run
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {vk : VerifyingKey (Fr r) G₁} {rd : Reads (Fr r) G₁} {q : Quot (Fr r)} {lin : Fr r × Fr r}
  {qs : Array (VerifierQuery (Fr r) G₁)}

omit [Group G₂] [Group Gₜ] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₂)] [Module (ZMod r) (Additive Gₜ)] in
/-- The three lists of `QueriesMatch` as one. -/
theorem matchList (hq : QueriesMatch p vk rd q lin qs) :
    qs.toList.map (fun v => (Schedule.seen v, v.eval, refValue v.commitment)) =
      p.protocol.queries.map fun s => ((s.1, rotPoint vk rd.x s.2), evalT p rd q s.1 s.2,
        some (comT p vk rd q lin s.1)) := by
  have hl : qs.toList.length = p.protocol.queries.length := by
    simpa using congrArg List.length hq.seen
  refine List.ext_getElem (by simpa using hl) fun i h1 h2 => ?_
  have e1 := List.getElem_of_eq hq.seen (i := i) (by simpa using h1)
  have e2 := List.getElem_of_eq hq.evals (i := i) (by simpa using h1)
  have e3 := List.getElem_of_eq hq.coms (i := i) (by simpa using h1)
  simp only [List.getElem_map] at e1 e2 e3 ⊢
  rw [e1, e2, e3]

omit [Group G₂] [Group Gₜ] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₂)] [Module (ZMod r) (Additive Gₜ)] in
/-- Every query of the plan is one of the run. -/
theorem query_of_plan (hq : QueriesMatch p vk rd q lin qs) {e : Option CommitSlot × ℤ}
    (he : e ∈ p.protocol.queries) : ∃ v ∈ qs.toList, Schedule.slotOf v.commitment = e.1 ∧
      v.point = rotPoint vk rd.x e.2 ∧ v.eval = evalT p rd q e.1 e.2 := by
  have h := List.mem_map_of_mem (f := fun s : Option CommitSlot × ℤ =>
    ((s.1, rotPoint vk rd.x s.2), evalT p rd q s.1 s.2, some (comT p vk rd q lin s.1))) he
  rw [← matchList hq] at h
  obtain ⟨v, hv, e⟩ := List.mem_map.mp h
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  exact ⟨v, hv, (Prod.mk.inj e1).1, (Prod.mk.inj e1).2, (Prod.mk.inj e2).1⟩

omit [Group G₂] [Group Gₜ] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₂)] [Module (ZMod r) (Additive Gₜ)] in
/-- The commitment of a query of the run has the value of its slot. -/
theorem refValue_query (hq : QueriesMatch p vk rd q lin qs) {v : VerifierQuery (Fr r) G₁}
    (hv : v ∈ qs.toList) :
    refValue v.commitment = some (comT p vk rd q lin (Schedule.slotOf v.commitment)) := by
  have h := List.mem_map_of_mem (f := fun v : VerifierQuery (Fr r) G₁ =>
    (Schedule.seen v, v.eval, refValue v.commitment)) hv
  rw [matchList hq] at h
  obtain ⟨s, -, e⟩ := List.mem_map.mp h
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  rw [← (Prod.mk.inj e2).2]
  exact congrArg (fun c => some (comT p vk rd q lin c)) (Prod.mk.inj e1).1

/-- The queries of a plan for the linearized polynomial: only one, in the current row. -/
theorem none_query (h : Checked I z p) {e : Option CommitSlot × ℤ}
    (he : e ∈ p.protocol.queries) (h0 : e.1 = none) : e = (none, 0) := by
  rw [h.queries] at he
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
  have : s.1 = none := h0
  unfold Schedule.queryShape at hs
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, Schedule.permShape, Schedule.lookupShape] at hs
  rcases hs with hs | rfl
  · exfalso
    grind
  · rfl

/-- **The comparison of the Reference on the queries of the run is that of the slots**: the only
    linear combination is compared with itself. -/
theorem kzg_beq (h : Checked I z p) (hq : QueriesMatch p vk rd q lin qs) :
    ∀ a ∈ qs.toList, ∀ b ∈ qs.toList,
      kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) a.commitment b.commitment =
        decide (Schedule.slotOf a.commitment = Schedule.slotOf b.commitment) := by
  have hl : qs.toList.length = p.protocol.queries.length := by
    simpa using congrArg List.length hq.seen
  have hnone : ∀ i (hi : i < qs.toList.length), Schedule.slotOf qs.toList[i].commitment = none →
      p.protocol.queries[i]? = some (none, 0) := by
    intro i hi h0
    have h1 := List.getElem_of_eq hq.seen (i := i) (by simpa using hi)
    simp only [List.getElem_map] at h1
    rw [List.getElem?_eq_getElem (hl ▸ hi)]
    exact congrArg some (none_query h (List.getElem_mem _)
      ((congrArg Prod.fst h1).symm.trans h0))
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  by_cases h0 : Schedule.slotOf qs.toList[i].commitment = none ∧
      Schedule.slotOf qs.toList[j].commitment = none
  · have hij : i = j := (List.Nodup.getElem?_inj (hl ▸ hi) h.queries_nodup).mp
      ((hnone i hi h0.1).trans (hnone j hj h0.2).symm)
    subst hij
    rw [decide_eq_true rfl]
    cases hc : qs.toList[i].commitment with
    | onePiece s c => rw [hc] at h0; cases h0.1
    | linear a b c => exact Schedule.kzgCommitBeq_linear a b c
  · cases hc : qs.toList[i].commitment with
    | onePiece s c =>
      cases hd : qs.toList[j].commitment with
      | onePiece t d =>
        show (s == t) = _
        rw [Bool.eq_iff_iff, beq_iff_eq]
        simp [Schedule.slotOf]
      | linear a b c => rfl
    | linear a b c =>
      cases hd : qs.toList[j].commitment with
      | onePiece t d => rfl
      | linear a b c => rw [hc, hd] at h0; exact absurd ⟨rfl, rfl⟩ h0

end Run

end Algebra.Stages.OpeningRef

end Midfall.Proofs
