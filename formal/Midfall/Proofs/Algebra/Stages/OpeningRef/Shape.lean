import Midfall.Proofs.Algebra.Stages.TranscriptVKey
import Midfall.Proofs.Grouping.Opening
import Midfall.Proofs.Algebra.Stages.OpeningRel
import Midfall.Proofs.Algebra.Stages.TranscriptVPoints

/-!
# Midfall.Proofs.Algebra.Stages.OpeningRef.Shape: the shape of an accepted key

## Purpose
The facts about a plan that the comparison of the code of the opening section with the typed opening
needs (`OpenShape`), from the checks of the planner. Layer: algebra (SPEC §10), part 1, group W6 of
docs/STAGES.md. That the schedule passes its own test is `Checked.opening_wf`.

## Main definitions
None.

## Main statements
* `openShape_of_plan`: **an accepted key has the shape.**
* `eval_com`: every evaluation is of a commitment of the proof or of the key, or of a committed
  instance column.

## Proof strategy
Every polynomial of a set is opened at every rotation of the set (`Checked.mem_queries`), and the
queries are the evaluations with the linearized polynomial (`evals_perm`). So each has its
evaluation, and the list of evaluations says of which commitment it is.

## Assumptions
None beyond the hypothesis that the planner accepts the key.

## Not covered
The addresses of the section: `Stages/Opening/`.

## References
`Midfall/Proofs/Grouping/Opening.lean` (`Checked.opening_wf`),
`Midfall/Proofs/Algebra/Stages/OpeningRel.lean` (`OpenShape`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Ir
open Midfall.Gen (Plan ProtocolPlan PointSet QuotientSizes)

namespace OpeningRef

/-! ### The evaluations and commitments of a plan -/

/-- The slots of the evaluations of the lookups are commitments. -/
theorem lookup_com : ∀ (ns : List ℕ) (l : ℕ) (e : CommitSlot × ℤ),
    e ∈ ProtocolPlan.lookupEvals l ns →
    (∃ i < ns.length, e.1 = .lookupM 0 (l + i)) ∨ e.1 ∈ ProtocolPlan.lookupComs l ns
  | [], _, _, h => by cases h
  | n :: ns, l, e, h => by
    simp only [ProtocolPlan.lookupEvals, List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at h
    simp only [ProtocolPlan.lookupComs, List.mem_append, List.mem_map, List.mem_singleton]
    rcases h with ((rfl | ⟨j, hj, rfl⟩) | rfl | rfl) | h
    · exact .inl ⟨0, by simp, rfl⟩
    · exact .inr (.inl (.inl ⟨j, hj, rfl⟩))
    · exact .inr (.inl (.inr rfl))
    · exact .inr (.inl (.inr rfl))
    · rcases lookup_com ns (l + 1) e h with ⟨i, hi, he⟩ | h
      · exact .inl ⟨i + 1, by simpa using hi, by rw [he]; congr 1; omega⟩
      · exact .inr (.inr h)

/-- The slots of the evaluations of the permutation products. -/
theorem perm_com (P : ProtocolPlan) : ∀ (n i : ℕ) (e : CommitSlot × ℤ), e ∈ P.permEvals i n →
    ∃ j < i + n, e.1 = .permProduct 0 j
  | 0, _, _, h => by cases h
  | n + 1, i, e, h => by
    simp only [ProtocolPlan.permEvals, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with ((rfl | rfl) | h) | h
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨i, by omega, rfl⟩
    · split at h
      · cases h
      · rw [List.mem_singleton] at h
        exact ⟨i, by omega, by rw [h]⟩
    · obtain ⟨j, hj, he⟩ := perm_com P n (i + 1) e h
      exact ⟨j, by omega, he⟩

/-- **Every evaluation is of a commitment of the proof or of the key**, or of a committed instance
    column. -/
theorem eval_com {I : GenInput} {F : Features} (h : KeyShape I)
    {e : CommitSlot × ℤ} (he : e ∈ (ProtocolPlan.ofKey I.vk F).evals) : match e.1 with
      | .instance_ _ _ => True
      | .anon _ => False
      | .fixed c => c < (ProtocolPlan.ofKey I.vk F).fixedColumns
      | .sigma i => i < (ProtocolPlan.ofKey I.vk F).permColumns
      | s => s ∈ (ProtocolPlan.ofKey I.vk F).commitments := by
  unfold ProtocolPlan.evals at he
  simp only [List.mem_append, or_assoc] at he
  rcases he with he | he | he | he | he | he | he
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp he
    trivial
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have := mem_advice I.vk.cs h.advicePhases (h.adviceQueries b (Array.mem_toList_iff.mp hb))
    simp only [ProtocolPlan.commitments, List.mem_append, List.mem_map]
    exact .inl (.inl (.inl (.inl ⟨_, this, rfl⟩)))
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ha).1
    exact h.fixedQueries b (Array.mem_toList_iff.mp hb)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    exact List.mem_range.mp hi
  · obtain ⟨j, hj, e1⟩ := perm_com _ _ _ _ he
    rw [e1]
    simp only [ProtocolPlan.commitments, List.mem_append, List.mem_map]
    exact .inl (.inl (.inr ⟨j, List.mem_range.mpr (by omega), rfl⟩))
  · rcases lookup_com _ _ _ he with ⟨i, hi, e1⟩ | h
    · rw [e1]
      simp only [ProtocolPlan.commitments, List.mem_append, List.mem_map]
      exact .inl (.inl (.inl (.inr ⟨i, List.mem_range.mpr hi, by simp⟩)))
    · have hm : e.1 ∈ (ProtocolPlan.ofKey I.vk F).commitments := by
        simp only [ProtocolPlan.commitments, List.mem_append]
        exact .inl (.inr h)
      obtain ⟨i, -, ⟨j, -, e1⟩ | e1⟩ := mem_lookupComs h <;> rw [e1] at hm ⊢ <;>
        exact hm
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    simp only [ProtocolPlan.commitments, List.mem_append, List.mem_map]
    exact .inr ⟨i, hi, rfl⟩

end OpeningRef

open OpeningRef

/-- **An accepted key has the shape that the section needs.**

    In words, for a plan that the planner returns:
    * `wf`: there is a point set, none is empty, and the three tables fit in their windows;
    * `evals`: a polynomial of a set has an evaluation in the proof at each rotation of the set;
    * `coms`: each such polynomial is a commitment of the proof, a column of the key, or a committed
      instance column;
    * `selectors`, `nodup`: the simple selectors are fixed columns, and no commitment has two
      places in the proof. -/
theorem openShape_of_plan {I : GenInput} {z : QuotientSizes} {p : Plan}
    (h : Plan.of I z = .ok p) : OpenShape p := by
  have hc := checked_of_plan h
  have hP := hc.protocol
  -- every opened polynomial has its evaluation
  have hev : ∀ S ∈ p.sets, ∀ s, some s ∈ S.coms → ∀ rot ∈ S.rots, (s, rot) ∈ p.protocol.evals := by
    intro S hS s hs rot hrot
    have h3 := hc.mem_queries hS hs hrot
    rw [hc.queries, ← (evals_perm I.vk _ hc.counts.2.1 (blinding_le _)).mem_iff,
      List.mem_append] at h3
    rcases h3 with h3 | h3
    · obtain ⟨e, he, e1⟩ := List.mem_map.mp h3
      obtain ⟨e2, e3⟩ := Prod.mk.inj e1
      rw [hP, ← Option.some.inj e2, ← e3]
      exact he
    · simp at h3
  refine ⟨hc.opening_wf, hev, ?_, ?_, ?_⟩
  · intro S hS s hs
    obtain ⟨rot, hrot⟩ := List.exists_mem_of_ne_nil _ (hc.nonempty S hS).1
    have := hev S hS s hs rot hrot
    rw [hP] at this ⊢
    exact eval_com hc.key this
  · intro c h
    rw [hP] at h ⊢
    exact List.mem_range.mp (List.mem_filter.mp h).1
  · rw [hP]
    exact commitments_nodup _ _

end Midfall.Proofs.Algebra.Stages
