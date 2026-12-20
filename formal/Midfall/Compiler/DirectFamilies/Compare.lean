import Midfall.Compiler.Polynomial

/-! A verified sparse polynomial comparison for whole accumulators.
Normalise the variable order in each monomial, sort the monomials,
then sum neighbouring coefficients in one pass. Soundness requires only
that sorting permutes entries. Each merge uses actual list equality. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

namespace Sparse

open Vm.Poly (Factors SumOfProducts value product expand)

abbrev Entry := Factors × FrR

def keyLE (a b : Nat × Nat) : Bool :=
  decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 ≤ b.2))

def factorsLE : Factors → Factors → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then factorsLE xs ys else keyLE a b

def order (ps : SumOfProducts) : SumOfProducts :=
  (ps.map fun p => (p.1.mergeSort keyLE, p.2)).mergeSort fun p q => factorsLE p.1 q.1

def push (acc : SumOfProducts) (p : Entry) : SumOfProducts :=
  match acc with
  | [] => [p]
  | q :: qs =>
    if p.1 = q.1 then (p.1, p.2 + q.2) :: qs else p :: acc

def collect (ps : SumOfProducts) : SumOfProducts := (order ps).foldl push []

variable (m : Memory)

private theorem value_sum (ps : SumOfProducts) :
    value m ps = (ps.map fun p => p.2 * product m p.1).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p
    rw [value, List.map_cons, List.sum_cons, ih]

private theorem value_perm {ps qs : SumOfProducts} (h : ps.Perm qs) :
    value m ps = value m qs := by
  rw [value_sum, value_sum]
  exact (h.map _).sum_eq

theorem value_order (ps : SumOfProducts) : value m (order ps) = value m ps := by
  unfold order
  rw [value_perm m (List.mergeSort_perm _ _)]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨ks, a⟩
    rw [List.map_cons, value, value, ih, Vm.Poly.product_perm m (List.mergeSort_perm _ _)]

private theorem value_push (acc : SumOfProducts) (p : Entry) :
    value m (push acc p) = p.2 * product m p.1 + value m acc := by
  rcases p with ⟨ks, a⟩
  cases acc with
  | nil => rfl
  | cons q qs =>
    rcases q with ⟨ls, b⟩
    by_cases h : ks = ls
    · subst ls
      simp [push, value, add_mul, add_assoc]
    · simp [push, value, h]

private theorem value_fold (ps acc : SumOfProducts) :
    value m (ps.foldl push acc) = value m ps + value m acc := by
  induction ps generalizing acc with
  | nil => simp [value]
  | cons p ps ih =>
    rcases p with ⟨ks, a⟩
    rw [List.foldl_cons, ih, value_push, value]
    dsimp only
    ac_rfl

theorem value_collect (ps : SumOfProducts) : value m (collect ps) = value m ps := by
  rw [collect, value_fold, value_order, value, add_zero]

end Sparse

def equivalent (x y : Term) : Bool :=
  (Sparse.collect (Vm.Poly.expand (.add x (.neg y)))).all fun p => decide (p.2 = 0)

theorem equivalent_sound {x y : Term} (ok : equivalent x y = true) (m : Memory) :
    x.eval m = y.eval m := by
  simp only [equivalent, List.all_eq_true, decide_eq_true_eq] at ok
  have h := Vm.Poly.vanishes m _ ok
  rw [Sparse.value_collect, Vm.Poly.value_expand, Term.eval, Term.eval, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

#assert_axioms Sparse.value_collect [propext, Classical.choice, Quot.sound] native []
#assert_axioms equivalent_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct.Structured
