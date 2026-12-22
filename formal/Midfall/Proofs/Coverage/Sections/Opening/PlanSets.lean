import Midfall.Proofs.Grouping.Sets

/-!
# Midfall.Proofs.Coverage.Sections.Opening.PlanSets: what the planner accepts

## Purpose
What the tests of the planner say of the polynomials in the point sets of a plan and of the counts
of its key. Layer: coverage (SPEC §3, §11).

## Main definitions
* `SlotOk P c`: the polynomial `c` is one that the lists of the plan `P` count.

## Main statements
* `slots_ok`: every polynomial of the opening queries is counted.
* `Checked.coms_ok`: **every polynomial of a point set of a plan is counted.**
* `Checked.limbs_pos`: the quotient has a limb. `Checked.selectors_lt`: the simple selectors are
  fixed columns.

## Proof strategy
A polynomial of a point set is one of a query (`Checked.mem_queries`), and the queries are a list
with seven parts, one for each kind of polynomial. The limbs are one, or one less than the degree,
which is at least 3.

## Assumptions
None beyond `Checked`, which every accepted key has (`checked_of_plan`).

## Not covered
That the planner succeeds on supported inputs (`Midfall/Proofs/Coverage/Sections/PlanOk.lean`), and
the test of the schedule (`Checked.opening_wf`, `Midfall/Proofs/Grouping/Opening.lean`).

## References
`Midfall/Gen/Plan/Protocol.lean`, `Opening.lean`, `Blocks.lean`; `docs/COVERAGE.md` §4, §5.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Open
open Midfall Midfall.Halo2 Midfall.Spec Midfall.Reference Midfall.Reference.Schedule Midfall.Gen

section
variable {p : ℕ} [Fact (Nat.Prime p)] {G : Type} (vk : VerifyingKey (Fr p) G)

/-! ### The polynomials of the queries -/

/-- **The polynomial is one that the lists of the plan count**: its number is below the length of
    the list for its kind. An advice column needs no condition: `comRef` looks for it in a list, and
    the end of the list is still a place inside the commitments. -/
def SlotOk (P : ProtocolPlan) : Option CommitSlot → Prop
  | some (.lookupM _ l) => l < P.helpers.length
  | some (.permProduct _ i) => i < P.permSets
  | some (.lookupHelper _ l j) => ∃ n, P.helpers[l]? = some n ∧ j < n
  | some (.lookupAcc _ l) => l < P.helpers.length
  | some (.trash _ i) => i < P.trash
  | some (.fixed c) => c < P.fixedColumns
  | some (.sigma i) => i < P.permColumns
  | _ => True

/-- **Every polynomial of the queries is counted.** Hypotheses: `hf`, the fixed queries are of
    existing columns; `hs`, there is one commitment for each column of the permutation. -/
theorem slots_ok (F : Features)
    (hf : ∀ q ∈ vk.cs.fixedQueries.toList, q.1.index < vk.cs.numFixedColumns)
    (hs : vk.permutation.commitments.size = vk.cs.permutation.columns.size)
    {c : Option CommitSlot} (hc : c ∈ (queryShape vk F).map (·.1)) :
    SlotOk (ProtocolPlan.ofKey vk F) c := by
  have hlen {l : Nat} (h : l < vk.cs.lookups.size) : l < (helperCounts vk).length := by
    simpa [helperCounts] using h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  simp only [queryShape, List.mem_append, or_assoc] at hq
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq; trivial
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq; trivial
  · simp only [permShape, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, rfl⟩
    · exact hi
    · exact hi
    · exact List.mem_range.mp (List.mem_reverse.mp (List.mem_of_mem_drop hi))
  · obtain ⟨⟨l, n⟩, hln, hq⟩ := List.mem_flatMap.mp hq
    have hl : l < vk.cs.lookups.size := List.mem_range.mp (List.of_mem_zip hln).1
    have hn : (helperCounts vk)[l]? = some n := by
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hln
      rw [List.getElem_zip, List.getElem_range] at he
      cases he
      exact List.getElem?_eq_getElem _
    simp only [lookupShape, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | ⟨j, hj, rfl⟩) | rfl | rfl
    · exact hlen hl
    · exact ⟨n, hn, hj⟩
    · exact hlen hl
    · exact hlen hl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; exact List.mem_range.mp hi
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq; exact hf q (List.mem_filter.mp hq').1
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact (hs ▸ List.mem_range.mp hi : i < vk.cs.permutation.columns.size)
  · rw [List.mem_singleton.mp hq]; trivial

end

/-! ### What the planner's tests give -/

section
variable {I : GenInput} {q : QuotientSizes} {p : Plan}

/-- **Every polynomial of a point set of a plan is one that the plan counts.** -/
theorem _root_.Midfall.Proofs.Checked.coms_ok (h : Checked I q p) :
    ∀ s ∈ p.sets, ∀ c ∈ s.coms, SlotOk p.protocol c := by
  intro s hs c hc
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ (h.nonempty s hs).1
  have hq := h.mem_queries hs hc hr
  rw [h.queries] at hq
  obtain ⟨e, he, h1⟩ := List.mem_map.mp hq
  rw [h.protocol]
  exact slots_ok I.vk _ (fun q hq => h.key.fixedQueries q (Array.mem_toList_iff.mp hq))
    h.counts.2.1 (List.mem_map.mpr ⟨e, he, congrArg Prod.fst h1⟩)

/-- **The quotient has a limb.** -/
theorem _root_.Midfall.Proofs.Checked.limbs_pos (h : Checked I q p) : 0 < p.protocol.limbs := by
  rw [h.protocol]
  show 0 < quotientLimbs I.vk (Features.of I.render)
  rw [h.counts.2.2]
  split
  · exact Nat.one_pos
  · have := degree_ge h.degree
    omega

/-- **The simple selectors of a plan are fixed columns.** -/
theorem _root_.Midfall.Proofs.Checked.selectors_lt (h : Checked I q p) :
    ∀ c ∈ p.protocol.selectors, c < p.protocol.fixedColumns := by
  rw [h.protocol]
  exact fun c hc => List.mem_range.mp (List.mem_filter.mp hc).1

end

end Midfall.Proofs.Coverage.Open
