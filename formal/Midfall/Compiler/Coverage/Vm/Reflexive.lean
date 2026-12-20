import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Arrange

/-! Prove that the existing polynomial equality validator accepts syntactically identical symbolic terms. Coefficients are grouped by a permutation class of monomials, so cancellation covers repetitions in every order and across negation. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Emit

open Midfall.CheckedGenerator.Arithmetic (Op labels arrange plan build compile values emit stack packet program constants peak)
open Midfall.CheckedGenerator.Coverage.Qvm.Trace (package foldPlan Sizes Counts Linked)


open Midfall.CheckedGenerator.Vm.Poly (Factors SumOfProducts collect scale expand)

private def bag (k : Factors) (xs : SumOfProducts) : List FrR :=
  xs.filterMap (fun p => if k.Perm p.1 then some p.2 else none)

private def bump (a : FrR) : List FrR → List FrR
  | [] => [a]
  | b :: bs => (a+b) :: bs

private theorem insert (k s : Factors) (a : FrR) (xs : SumOfProducts) :
    bag k (Vm.Poly.insert s a xs) =
      if k.Perm s then bump a (bag k xs) else bag k xs := by
  induction xs with
  | nil =>
    by_cases h : k.Perm s <;> simp [bag,Vm.Poly.insert,h,bump]
  | cons p xs ih =>
    obtain ⟨t,b⟩ := p
    rw [Vm.Poly.insert]
    by_cases hs : s.Perm t
    · rw [ite_eq_left hs]
      have hc : k.Perm t ↔ k.Perm s :=
        ⟨fun h => h.trans hs.symm,fun h => h.trans hs⟩
      by_cases h : k.Perm s <;> simp [bag,hc,h,bump]
    · rw [ite_eq_right hs]
      by_cases h : k.Perm s
      · have ht : ¬ k.Perm t := fun he => hs (h.symm.trans he)
        simp only [bag,List.filterMap_cons,ht,ite_false] at ih ⊢
        exact ih
      · rw [ite_eq_right h] at ih ⊢
        by_cases ht : k.Perm t <;> simp [bag,ht] at ih ⊢ <;> exact ih

private theorem bag_collect (k : Factors) (xs : SumOfProducts) :
    (bag k (collect xs) = [] ∧ (bag k xs).sum = 0) ∨
      bag k (collect xs) = [(bag k xs).sum] := by
  induction xs with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons p xs ih =>
    obtain ⟨t,b⟩ := p
    rw [collect,insert]
    by_cases h : k.Perm t
    · rw [ite_eq_left h]
      have he : bag k ((t,b) :: xs) = b :: bag k xs := by simp [bag,h]
      right
      rw [he,List.sum_cons]
      rcases ih with ⟨ih,hz⟩ | ih
      · rw [ih,hz,add_zero]
        rfl
      · rw [ih]
        rfl
    · have he : bag k ((t,b) :: xs) = bag k xs := by simp [bag,h]
      rw [ite_eq_right h,he]
      exact ih

private theorem bag_neg (k : Factors) (xs : SumOfProducts) :
    (bag k (scale [] (-1) xs)).sum = -(bag k xs).sum := by
  induction xs with
  | nil => simp [bag,scale]
  | cons p xs ih =>
    obtain ⟨s,a⟩ := p
    by_cases h : k.Perm s <;> simp [bag,scale,h] at ih ⊢ <;> simp [ih,add_comm]

private theorem zero (k : Factors) (t : Vm.Term) :
    (bag k (expand (.add t (.neg t)))).sum = 0 := by
  have he : ∀ xs ys, bag k (xs ++ ys) = bag k xs ++ bag k ys := by
    intros; simp [bag]
  rw [expand,expand,he,List.sum_append,bag_neg,add_neg_cancel]

theorem reflexive (t : Vm.Term) : Vm.equivalent t t = true := by
  apply List.all_eq_true.mpr
  rintro ⟨k,a⟩ h
  apply decide_eq_true
  have hm : a ∈ bag k (collect (expand (.add t (.neg t)))) :=
    List.mem_filterMap.mpr ⟨_,h,ite_eq_left (List.Perm.refl k)⟩
  rcases bag_collect k (expand (.add t (.neg t))) with ⟨he,_⟩ | he
  · rw [he] at hm; contradiction
  · rw [he,zero,List.mem_singleton] at hm
    exact hm

end Emit

end Qvm

#assert_axioms Qvm.Emit.reflexive [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

