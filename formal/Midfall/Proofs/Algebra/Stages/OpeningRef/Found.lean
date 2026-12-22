import Midfall.Proofs.Algebra.Stages.OpeningRef.Groups

/-!
# Midfall.Proofs.Algebra.Stages.OpeningRef.Found: the verifier groups its queries as the plan does

## Purpose
Three facts: no point set of a plan is empty; on queries that are the plan's the grouping of the
verifier succeeds with the plan's sets, if the points of each set are different; if they are not,
the grouping refuses. Layer: algebra (SPEC §10), part 2, group V6 of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `sets_nonempty`: **no point set of a plan is empty.**
* `groups_ok`: **the grouping succeeds and its groups are the plan's** (`Grouped`).
* `groups_err`: **the grouping refuses when two points of a set are equal.**

## Proof strategy
The names of the verifier's queries are the plan's queries with each rotation replaced by its point
(`names_run`). For `groups_ok` the replacement separates the rotations, so `grouping_ok` applies and
`Rename` gives the plan's groups. For `groups_err` two rotations of one set with one point give a
commitment that is opened twice at that point, and `grouping_err` applies.

## Assumptions
`QueriesMatch` (proved by `linearize_ok`), and that the planner accepts the key.

## Not covered
What `multi_prepare` does with the groups: `BuildQ` of this folder.

## References
Rust `proofs/src/poly/kzg/utils.rs:37-133`; `Midfall/Proofs/Algebra/Stages/OpeningGroups.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Gen (Plan PointSet QuotientSizes)
open Grouping OpeningRef

/-- **No point set of a plan is empty**, and a set has at least one polynomial.

    In words: a set is made for a commitment that is opened somewhere, so it has a point and that
    commitment. The Rust code relies on it: it reads the first entry of each set
    (`arithmetic.rs:310`). -/
theorem sets_nonempty {I : GenInput} {z : QuotientSizes} {p : Plan} (h : Plan.of I z = .ok p) :
    ∀ S ∈ p.sets, S.rots ≠ [] ∧ S.coms ≠ [] :=
  (checked_of_plan h).nonempty

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {I : GenInput} {z : QuotientSizes} {p : Plan}
  {g1 : G1Codec G₁} {vk : VerifyingKey (Fr r) G₁} {rd : Reads (Fr r) G₁} {q : Quot (Fr r)}
  {lin : Fr r × Fr r} {qs : Array (VerifierQuery (Fr r) G₁)}

omit [Group G₂] [Group Gₜ] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₂)] [Module (ZMod r) (Additive Gₜ)] in
/-- The names of the run's queries are those of the plan, with the points at `x`. -/
theorem OpeningRef.names_run (hq : QueriesMatch p vk rd q lin qs) :
    names Schedule.slotOf qs.toList = rename (rotPoint vk rd.x) p.protocol.queries := hq.seen

omit [Group G₂] [Group Gₜ] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₂)] [Module (ZMod r) (Additive Gₜ)] in
/-- **The evaluations of an entry are the claimed evaluations of its polynomial at the rotations of
    its set, in the order of the set.** -/
theorem OpeningRef.evals_run (h : Checked I z p) (hq : QueriesMatch p vk rd q lin qs)
    (hs : Sep (rotPoint vk rd.x) p.protocol.queries) {cm : Array (CD (Fr r) G₁)}
    {ps : Array (Array (Fr r))} (hG : IsGrouping Schedule.slotOf qs.toList cm ps)
    {cd : CD (Fr r) G₁} (hcd : cd ∈ cm.toList) {i : ℕ}
    (hi : Schedule.slotOf cd.commitment ∈ groupKeys p.protocol.queries i) :
    cd.evals.toList = (groupPoints p.protocol.queries i).map
      (evalT p rd q (Schedule.slotOf cd.commitment)) := by
  set Q := p.protocol.queries with hQ
  set c := Schedule.slotOf cd.commitment with hc
  have hL := names_run hq
  have hsz := hG.size cd hcd
  rw [hL, numbers_rename hs, ← hc] at hsz
  obtain ⟨-, -, hget⟩ := mem_groupKeys hi
  have hpts : groupPoints Q i = (numbers Q c).map fun n => (points Q).getD n 0 := by
    unfold groupPoints
    rw [hget, filterMap_getElem? _ 0 fun n hn => lt_points hn]
  refine List.ext_getElem? fun j => ?_
  by_cases hj : j < (numbers Q c).length
  · obtain ⟨n, hnj⟩ : ∃ n, (numbers Q c)[j]? = some n := ⟨_, List.getElem?_eq_getElem hj⟩
    have hnm := List.mem_of_getElem? hnj
    obtain ⟨rot, hrot⟩ : ∃ rot, (points Q)[n]? = some rot :=
      ⟨_, List.getElem?_eq_getElem (lt_points hnm)⟩
    have hrotm : rot ∈ groupPoints Q i := by
      rw [hpts]
      exact List.mem_map.mpr ⟨n, hnm, by simp [List.getD_eq_getElem?_getD, hrot]⟩
    obtain ⟨v, hv, e1, e2, e3⟩ := query_of_plan hq (mem_of_group hi hrotm)
    have h1 := hG.evals cd hcd v hv (e1.trans hc)
    have h2 : (points (rename (rotPoint vk rd.x) Q)).idxOf v.point = n := by
      obtain ⟨hn, hn'⟩ := List.getElem?_eq_some_iff.mp hrot
      rw [points_rename hs, e2, idxOf_map (List.mem_of_getElem? hrot), ← hn']
      · exact (firsts_nodup _).idxOf_getElem n hn
      · intro x hx y hy e
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (mem_firsts.mp hx)
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (mem_firsts.mp hy)
        exact hs a ha b hb e
    have h3 : (numbers Q c).idxOf n = j := by
      rw [← (List.getElem?_eq_some_iff.mp hnj).2]
      exact (numbers_nodup h.queries_nodup _).idxOf_getElem j hj
    rw [hL, h2, numbers_rename hs, e1, h3] at h1
    rw [Array.getElem?_toList, h1, e3, hpts, List.map_map, List.getElem?_map, hnj]
    simp [List.getD_eq_getElem?_getD, hrot]
  · rw [List.getElem?_eq_none (by rw [Array.length_toList, hsz]; omega),
      List.getElem?_eq_none (by rw [hpts]; simpa using hj)]

end

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **When the points of each set are distinct, the Reference finds the plan's sets.**

    In words: let `qs` be the queries that the plan predicts. If no point set of the plan has two
    equal points at the challenge `x`, then `constructIntermediateSets` succeeds and its groups are
    the plan's (`Grouped`): the points, the commitments in order, the evaluations by point.

    Which checks of the planner it needs: no repeated query, different rotations are different
    points at 1, and, for `x = 0` only, the check of the number of sets (`sep_of_sets`). -/
theorem groups_ok {I : GenInput} {z : QuotientSizes} {p : Plan} (hp : Plan.of I z = .ok p)
    {g1 : G1Codec G₁} {vk : VerifyingKey (Fr r) G₁} (hk : I.vk = vk.mapG g1.toEip)
    {rd : Reads (Fr r) G₁} {q : Quot (Fr r)} {lin : Fr r × Fr r}
    {qs : Array (VerifierQuery (Fr r) G₁)} (hq : QueriesMatch p vk rd q lin qs)
    (hx : ∀ S ∈ p.sets, (S.rots.map (rotPoint vk rd.x)).Nodup) :
    ∃ cm ps, constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs = .ok (cm, ps) ∧
      Grouped p vk rd q lin cm ps := by
  have h := checked_of_plan hp
  have hrot : rotPoint I.vk rd.x = rotPoint vk rd.x := by rw [hk]; rfl
  have hs : Sep (rotPoint vk rd.x) p.protocol.queries :=
    hrot ▸ h.sep_of_sets fun S hS => hrot ▸ hx S hS
  have hL := names_run hq
  obtain ⟨cm, ps, h1, hG⟩ := grouping_ok (kzg_beq (G₂ := G₂) (Gₜ := Gₜ) h hq)
    (hL ▸ rename_nodup hs h.queries_nodup)
  have hord : sortedSets ps = order p.protocol.queries := by
    unfold sortedSets
    rw [hG.order_eq, hL, order_rename hs]
  refine ⟨cm, ps, h1, ?_, ?_, ?_⟩
  · intro cd hcd
    have hcd := Array.mem_toList_iff.mpr hcd
    rw [hG.index cd hcd, hG.size_eq]
    refine List.idxOf_lt_length_of_mem (numbers_mem_sets ?_)
    rw [← hG.keys]
    exact List.mem_map_of_mem hcd
  · rw [hord, h.sets_eq, groupSets, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    rw [hG.getD, hL, groupPoints_rename hs]
    rfl
  · rw [hord, h.sets_eq, groupSets, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    have hkeys := hG.keys_eq i
    rw [hL, groupKeys_rename hs] at hkeys
    show _ = (groupKeys p.protocol.queries i).map fun c =>
      (some (comT p vk rd q lin c), (groupPoints p.protocol.queries i).map (evalT p rd q c))
    rw [← hkeys, List.map_map]
    refine List.map_congr_left fun cd hcd => ?_
    have hm := hkeys ▸ List.mem_map_of_mem (f := fun cd : CD (Fr r) G₁ =>
      Schedule.slotOf cd.commitment) hcd
    have hcd := (List.mem_filter.mp hcd).1
    obtain ⟨v, hv, e⟩ := hG.src cd hcd
    refine Prod.ext ?_ (evals_run h hq hs hG hcd hm)
    show refValue cd.commitment = some (comT p vk rd q lin (Schedule.slotOf cd.commitment))
    rw [e, refValue_query hq hv]

/-- **When a set has two equal points, the Reference refuses the queries.**

    In words: the polynomials of that set are opened at two rotations whose points are equal. These
    are two queries of one commitment at one point, and the grouping fails on them. This happens
    for `x = 0` only, but the statement does not need to say it. The hypothesis on the key is not
    used; it is in the statement so that both theorems have the same hypotheses. -/
theorem groups_err {I : GenInput} {z : QuotientSizes} {p : Plan} (hp : Plan.of I z = .ok p)
    {g1 : G1Codec G₁} {vk : VerifyingKey (Fr r) G₁} (_hk : I.vk = vk.mapG g1.toEip)
    {rd : Reads (Fr r) G₁} {q : Quot (Fr r)} {lin : Fr r × Fr r}
    {qs : Array (VerifierQuery (Fr r) G₁)} (hq : QueriesMatch p vk rd q lin qs)
    (hx : ∃ S ∈ p.sets, ¬ (S.rots.map (rotPoint vk rd.x)).Nodup) :
    ∃ e, constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs = .error e := by
  have h := checked_of_plan hp
  refine grouping_err (kzg_beq (G₂ := G₂) (Gₜ := Gₜ) h hq) fun hn => ?_
  obtain ⟨S, hS, hS'⟩ := hx
  refine hS' ((h.rots_nodup S hS).map_on fun i hi j hj e => ?_)
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (h.nonempty S hS).2
  rw [names_run hq] at hn
  have := List.inj_on_of_nodup_map hn (h.mem_queries hS hc hi) (h.mem_queries hS hc hj)
    (Prod.ext rfl e)
  exact congrArg Prod.snd this

end

end Midfall.Proofs.Algebra.Stages
