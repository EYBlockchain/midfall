import Midfall.Compiler.Coverage.Vm.Order

/-! Completeness for the same sparse algebra check used by the generated-code validators. -/

set_option autoImplicit false

noncomputable section

namespace Midfall.CheckedGenerator.Coverage.Formal

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Direct.Structured
open Vm.Poly (Factors SumOfProducts expand)
open Vm.Execution (plus times)
open AddMonoidAlgebra (single)


theorem total_push (ps : SumOfProducts) (p : Sparse.Entry) :
    total (Sparse.push ps p) = entry p + total ps := by
  cases ps with
  | nil => exact cons _ _
  | cons q qs =>
    rw [Sparse.push]
    split
    next e =>
      rw [cons,cons,← add_assoc,entry,entry,entry]
      simp only [e,AddMonoidAlgebra.single_add]
    next => exact cons _ _

theorem total_fold (ps acc : SumOfProducts) :
    total (ps.foldl Sparse.push acc) = total ps + total acc := by
  induction ps generalizing acc with
  | nil => rw [List.foldl_nil,nil,zero_add]
  | cons p ps ih =>
    rw [List.foldl_cons,ih,total_push,cons]
    ac_rfl

theorem total_collect (ps : SumOfProducts) : total (Sparse.collect ps) = total ps := by
  rw [Sparse.collect,total_fold,total_order,nil,add_zero]

theorem after_push {acc : SumOfProducts} {p q : Sparse.Entry} (h : q ∈ Sparse.push acc p) :
    q.1 = p.1 ∨ q ∈ acc := by
  cases acc with
  | nil => exact .inl (by rw [show q = p from List.mem_singleton.mp h])
  | cons a as' =>
    rw [Sparse.push] at h
    split at h <;> rcases List.mem_cons.mp h with rfl|h
    · exact .inl rfl
    · exact .inr (List.mem_cons_of_mem _ h)
    · exact .inl rfl
    · exact .inr h

theorem strictly {acc : SumOfProducts} {p : Sparse.Entry} (h : Strict acc)
    (hp : ∀ a ∈ acc, rank a.1 ≤ rank p.1) : Strict (Sparse.push acc p) := by
  cases acc with
  | nil => exact List.pairwise_singleton _ _
  | cons q qs =>
    rw [Sparse.push]
    have hf := List.pairwise_cons.mp h
    split
    next e =>
      refine List.pairwise_cons.mpr ⟨?_,hf.2⟩
      intro a ha
      change rank a.1 < rank p.1
      rw [e]
      exact hf.1 a ha
    next e =>
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      have hq := hp q List.mem_cons_self
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact lt_of_le_of_ne hq fun E => e (rank_inj E.symm)
      exact lt_of_lt_of_le (hf.1 a ha) hq

theorem unique {ps acc : SumOfProducts} (hs : Sorted ps) (hn : Normal ps)
    (ha : Strict acc) (hb : Normal acc)
    (hc : ∀ a ∈ acc, ∀ p ∈ ps, rank a.1 ≤ rank p.1) :
    Strict (ps.foldl Sparse.push acc) ∧ Normal (ps.foldl Sparse.push acc) := by
  induction ps generalizing acc with
  | nil => exact ⟨ha,hb⟩
  | cons p ps ih =>
    have hsp := List.pairwise_cons.mp hs
    rw [List.foldl_cons]
    refine ih hsp.2 (fun q hq => hn q (List.mem_cons_of_mem _ hq))
      (strictly ha fun a h => hc a h p List.mem_cons_self) ?_ ?_
    · intro q hq
      rcases after_push hq with e|e
      · rw [e]
        exact hn _ List.mem_cons_self
      exact hb _ e
    · intro q hq a h
      rcases after_push hq with e|e
      · rw [e]
        exact hsp.1 a h
      exact hc _ e a (List.mem_cons_of_mem _ h)

theorem fresh (ps : SumOfProducts) (m : Monomial)
    (h : ∀ p ∈ ps, m ≠ (p.1 : Monomial)) : (total ps).coeff m = 0 := by
  induction ps with
  | nil => rw [nil,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  | cons p ps ih =>
    rw [cons,entry,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne (h _ List.mem_cons_self),ih (fun q e => h q (List.mem_cons_of_mem _ e)),
      add_zero]

theorem vanish {ps : SumOfProducts} (hs : Strict ps) (hn : Normal ps) (ht : total ps = 0) :
    ∀ p ∈ ps, p.2 = 0 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hsp := List.pairwise_cons.mp hs
    have h' : (total ps).coeff p.1 = 0 := by
      apply fresh
      intro q h e
      have he := (hn _ List.mem_cons_self).equal (hn _ (List.mem_cons_of_mem _ h)) e
      exact (ne_of_lt (hsp.1 q h)) (congrArg rank he.symm)
    rw [cons] at ht
    have hv := congrArg (fun f : Algebra => f.coeff p.1) ht
    simp only [entry,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same,h',add_zero,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hv
    rw [entry,hv,AddMonoidAlgebra.single_zero,zero_add] at ht
    intro q h
    rcases List.mem_cons.mp h with rfl|h
    · exact hv
    exact ih hsp.2 (fun a ha => hn a (List.mem_cons_of_mem _ ha)) ht _ h

theorem complete {x y : Vm.Term} (h : form x = form y) : equivalent x y = true := by
  simp only [equivalent,List.all_eq_true,decide_eq_true_eq]
  let ps := expand (.add x (.neg y))
  have H := unique (acc := []) (sorted_order ps) (normal_order ps)
    List.Pairwise.nil (by simp [Normal]) (by simp)
  exact vanish H.1 H.2 (by
    rw [total_collect,expansion,form,form,h,add_neg_cancel])

#assert_axioms total_push [propext, Classical.choice, Quot.sound] native []
#assert_axioms total_fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms total_collect [propext, Classical.choice, Quot.sound] native []
#assert_axioms after_push [propext, Classical.choice, Quot.sound] native []
#assert_axioms strictly [propext, Classical.choice, Quot.sound] native []
#assert_axioms unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms fresh [propext, Classical.choice, Quot.sound] native []
#assert_axioms vanish [propext, Classical.choice, Quot.sound] native []
#assert_axioms complete [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Formal

