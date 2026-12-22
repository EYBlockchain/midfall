import Midfall.Gen.Plan.Direct.Section

/-!
# Midfall.Proofs.Quotient.Direct.Neighbours: the runs of neighbouring addresses

## Purpose
The section copies the limbs of a vector in runs: limbs whose evaluations are neighbours in memory
are copied together. `runLens` gives the lengths of these runs. This file proves that the runs cover
the whole list, and that the addresses inside a run are neighbours. Layer: the quotient compiler
(SPEC §7).

## Main definitions
None.

## Main statements
* `runLens_sum`: the runs cover the list. `runLens_pos`: none is empty.
* `runLens_step`: **inside a run each address is 32 more than the one before it.**

## Proof strategy
Induction along the definition of `runLens`. A run is given by the runs before it, whose total
length is where it starts.

## Assumptions
None.

## Not covered
The copy itself: `Midfall/Proofs/Algebra/Stages/Direct/Prepare.lean`.

## References
`Midfall/Gen/Plan/Direct/Section.lean` (`runLens`, `copyPC`); PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient.Direct
open Midfall.Gen.Direct

/-- **The runs cover the list.** -/
theorem runLens_sum (l : List Nat) : (runLens l).sum = l.length := by
  induction l using runLens.induct with
  | case1 => rfl
  | case2 a => rfl
  | case3 a as n ns h ih =>
      rw [h] at ih
      simp only [List.sum_cons, List.length_cons] at ih ⊢
      simp only [runLens, h, ite_true, List.sum_cons]
      omega
  | case4 a b as n ns h hb ih =>
      rw [h] at ih
      simp only [List.sum_cons, List.length_cons] at ih ⊢
      simp only [runLens, h, hb, ite_false, List.sum_cons]
      omega
  | case5 a b as h ih => rw [h] at ih; simp at ih

/-- **Inside a run each address is 32 more than the one before it.**

    `ms` are the runs before the run with the length `n`; so the run starts at place `ms.sum`. -/
theorem runLens_step (l : List Nat) : ∀ {ms rest : List Nat} {n : Nat},
    runLens l = ms ++ n :: rest → ∀ j < n,
      ∃ a, l[ms.sum]? = some a ∧ l[ms.sum + j]? = some (a + 32 * j) := by
  -- Strategy: the first run is the one of the tail with one more address, or an address alone;
  -- every later run is one of the tail, one place further on.
  induction l using runLens.induct with
  | case1 => intro ms rest n h; simp [runLens] at h
  | case2 a =>
      intro ms rest n h j hj
      cases ms with
      | nil =>
          simp only [runLens, List.nil_append, List.cons.injEq] at h
          exact ⟨a, by simp, by simp [show j = 0 by omega]⟩
      | cons m ms => simp [runLens] at h
  | case3 a as n₁ ns h₁ ih =>
      intro ms rest n h j hj
      simp only [runLens, h₁, ite_true] at h
      cases ms with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          cases j with
          | zero => exact ⟨a, by simp, by simp⟩
          | succ j =>
              obtain ⟨b, h2, h3⟩ := ih (ms := []) h₁ j (by omega)
              simp only [List.sum_nil, List.getElem?_cons_zero, Option.some.injEq,
                Nat.zero_add] at h2 h3
              refine ⟨a, by simp, ?_⟩
              simp only [List.sum_nil, Nat.zero_add, List.getElem?_cons_succ, h3]
              exact congrArg some (by omega)
      | cons m ms =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨b, h2, h3⟩ := ih (ms := n₁ :: ms) (by rw [h₁, h.2]; rfl) j hj
          simp only [List.sum_cons] at h2 h3
          refine ⟨b, ?_, ?_⟩
          · rw [List.sum_cons, show m + ms.sum = n₁ + ms.sum + 1 by omega,
              List.getElem?_cons_succ, h2]
          · rw [List.sum_cons, show m + ms.sum + j = n₁ + ms.sum + j + 1 by omega,
              List.getElem?_cons_succ, h3]
  | case4 a b as n₁ ns h₁ hb ih =>
      intro ms rest n h j hj
      simp only [runLens, h₁, hb, ite_false] at h
      cases ms with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          exact ⟨a, by simp, by simp [show j = 0 by omega]⟩
      | cons m ms =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨c, h2, h3⟩ := ih (ms := ms) (by rw [h₁, h.2]) j hj
          refine ⟨c, ?_, ?_⟩
          · rw [List.sum_cons, show m + ms.sum = ms.sum + 1 by omega,
              List.getElem?_cons_succ, h2]
          · rw [List.sum_cons, show m + ms.sum + j = ms.sum + j + 1 by omega,
              List.getElem?_cons_succ, h3]
  | case5 a b as h₁ ih =>
      have := runLens_sum (b :: as)
      rw [h₁] at this; simp at this

/-- **No run is empty.** -/
theorem runLens_pos (l : List Nat) : ∀ n ∈ runLens l, n ≠ 0 := by
  induction l using runLens.induct with
  | case1 => simp [runLens]
  | case2 a => simp [runLens]
  | case3 a as n ns h ih =>
      rw [h] at ih
      simp only [List.forall_mem_cons] at ih
      simp only [runLens, h, ite_true, List.forall_mem_cons]
      exact ⟨by omega, ih.2⟩
  | case4 a b as n ns h hb ih =>
      rw [h] at ih
      simp only [runLens, h, hb, ite_false, List.forall_mem_cons] at ih ⊢
      exact ⟨by omega, ih⟩
  | case5 a b as h ih =>
      have := runLens_sum (b :: as)
      rw [h] at this; simp at this

end Midfall.Proofs.Quotient.Direct
