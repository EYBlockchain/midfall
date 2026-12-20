import Midfall.Compiler.Coverage.Vm.Algebra

/-! The exact list comparators in sparse normalization are lexicographic orders. -/

set_option autoImplicit false

noncomputable section

namespace Midfall.CheckedGenerator.Coverage.Formal

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Direct.Structured
open Vm.Poly (Factors SumOfProducts expand)
open Vm.Execution (plus times)
open AddMonoidAlgebra (single)


def rank (ks : Factors) := ks.map (toLex : Var → Lex Var)
theorem rank_inj : Function.Injective rank := List.map_injective_iff.mpr toLex.injective

theorem key_iff (a b : Var) : Sparse.keyLE a b = true ↔ toLex a ≤ toLex b := by
  simp only [Sparse.keyLE,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,Prod.Lex.toLex_le_toLex]

theorem cons_iff {a b : Lex Var} {xs ys : List (Lex Var)} :
    a :: xs ≤ b :: ys ↔ a < b ∨ a = b ∧ xs ≤ ys := by
  rw [le_iff_lt_or_eq,le_iff_lt_or_eq]
  constructor
  · rintro (t|e)
    · cases t with
      | rel t => exact .inl t
      | cons t => exact .inr ⟨rfl,.inl t⟩
    · cases e
      exact .inr ⟨rfl,.inr rfl⟩
  · rintro (t|⟨rfl,t|rfl⟩)
    · exact .inl (.rel t)
    · exact .inl (.cons t)
    · exact .inr rfl

theorem factors_iff (ks ls : Factors) : Sparse.factorsLE ks ls = true ↔ rank ks ≤ rank ls := by
  induction ks generalizing ls with
  | nil => cases ls with
    | nil => exact iff_of_true rfl le_rfl
    | cons => exact iff_of_true rfl (le_of_lt .nil)
  | cons k ks ih =>
    cases ls with
    | nil => simp [Sparse.factorsLE,rank]
    | cons l ls =>
      rw [Sparse.factorsLE,rank,rank,List.map_cons,List.map_cons,cons_iff]
      by_cases h : k = l
      · subst l
        simpa [rank] using ih ls
      have he : toLex k ≠ toLex l := fun e => h (toLex.injective e)
      rw [ite_eq_right (by simpa only [beq_iff_eq] using h),key_iff]
      simp only [he,false_and,or_false]
      exact ⟨fun h' => lt_of_le_of_ne h' he,le_of_lt⟩

def Canon (ks : Factors) := ks.Pairwise (fun a b => toLex a ≤ toLex b)

theorem Canon.equal {ks ls : Factors} (h : Canon ks) (k : Canon ls)
    (e : (ks : Monomial) = ls) : ks = ls :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hp hq => toLex.injective (le_antisymm hp hq))
    h k (Multiset.coe_eq_coe.mp e)

theorem canonical (ks : Factors) : Canon (ks.mergeSort Sparse.keyLE) := by
  have H := List.pairwise_mergeSort (le := Sparse.keyLE)
    (by simp only [key_iff]; exact fun _ _ _ => le_trans)
    (by simp only [Bool.or_eq_true,key_iff]; exact fun _ _ => le_total _ _) ks
  exact H.imp fun {_ _} => (key_iff _ _).mp

def Normal (ps : SumOfProducts) := ∀ p ∈ ps, Canon p.1
def Sorted (ps : SumOfProducts) := ps.Pairwise (fun p q => rank p.1 ≤ rank q.1)
def Strict (ps : SumOfProducts) := ps.Pairwise (fun p q => rank q.1 < rank p.1)

theorem normal_order (ps : SumOfProducts) : Normal (Sparse.order ps) := by
  intro p h
  rw [Sparse.order,List.mem_mergeSort] at h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
  exact canonical _

theorem sorted_order (ps : SumOfProducts) : Sorted (Sparse.order ps) := by
  unfold Sorted Sparse.order
  have H := List.pairwise_mergeSort (le := fun p q : Sparse.Entry => Sparse.factorsLE p.1 q.1)
    (by simp only [factors_iff]; exact fun _ _ _ => le_trans)
    (by simp only [Bool.or_eq_true,factors_iff]; exact fun _ _ => le_total _ _)
    (ps.map fun p => (p.1.mergeSort Sparse.keyLE, p.2))
  exact H.imp fun {_ _} => (factors_iff _ _).mp

theorem total_order (ps : SumOfProducts) : total (Sparse.order ps) = total ps := by
  rw [Sparse.order,perm (List.mergeSort_perm _ _)]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,cons,cons,ih,entry,entry]
    exact congrArg (fun m => single m p.2 + total ps)
      (Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _))

#assert_axioms rank_inj [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms cons_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms factors_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Canon.equal [propext, Classical.choice, Quot.sound] native []
#assert_axioms canonical [propext, Classical.choice, Quot.sound] native []
#assert_axioms normal_order [propext, Classical.choice, Quot.sound] native []
#assert_axioms sorted_order [propext, Classical.choice, Quot.sound] native []
#assert_axioms total_order [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Formal

