import Midfall.Compiler.DirectFamilies.Simulation

/-! Source LogUp computes products with one factor removed by inverting
that factor. The field polynomial used by the compiler is the derivative
of the product at translation zero. Equality requires precisely the source
nonzero tests. These lemmas also determine the exact failure when any
denominator is zero. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

def product : List Term → Term
  | [] => .lit 1
  | x :: xs => .mul x (product xs)

def derivative : List Term → Term
  | [] => .lit 0
  | x :: xs => .add (product xs) (.mul x (derivative xs))

@[simp] theorem nonzero_nil (m : Memory) : nonzero m [] := by
  simp [nonzero]

@[simp] theorem nonzero_cons (m : Memory) (x : Term) (xs : List Term) :
    nonzero m (x :: xs) ↔ x.eval m ≠ 0 ∧ nonzero m xs := by
  simp [nonzero]

@[simp] theorem nonzero_append (m : Memory) (xs ys : List Term) :
    nonzero m (xs ++ ys) ↔ nonzero m xs ∧ nonzero m ys := by
  simp [nonzero, or_imp, forall_and]

theorem product_eval (m : Memory) (xs : List Term) :
    (product xs).eval m = (xs.map (Term.eval m)).prod := by
  induction xs <;> simp [product, Term.eval, *]

theorem product_fold (m : Memory) (xs : Array Term) :
    (xs.map (Term.eval m)).foldl (· * ·) 1 = (product xs.toList).eval m := by
  rw [← Array.foldl_toList, Array.toList_map, ← List.prod_eq_foldl, product_eval]

theorem derivative_eval (m : Memory) (xs : List Term) (h : nonzero m xs) :
    (derivative xs).eval m =
      (product xs).eval m * (xs.map fun x => (x.eval m)⁻¹).sum := by
  induction xs with
  | nil => simp [derivative, Term.eval]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := (nonzero_cons _ _ _).mp h
    simp only [derivative, product, Term.eval, List.map_cons, List.sum_cons, ih ht]
    rw [mul_add, mul_comm (x.eval m) ((product xs).eval m), mul_inv_cancel_right₀ hx]
    ac_rfl

def partialAt (p x : FrR) : Except Fault FrR :=
  match invert x with
  | none => .error inverseFault
  | some y => .ok (p * y)

private theorem partials_go (m : Memory) (p : FrR) (xs : List Term) (acc : Array FrR) :
    mapExceptArray.go (partialAt p) (xs.map (Term.eval m)) acc =
      if nonzero m xs then .ok (acc ++ (xs.map fun x => p * (x.eval m)⁻¹).toArray)
      else .error inverseFault := by
  induction xs generalizing acc with
  | nil => simp [mapExceptArray.go]
  | cons x xs ih =>
    rw [List.map_cons, mapExceptArray.go]
    by_cases hx : x.eval m = 0
    · simp [partialAt, invert, hx, Bind.bind, Except.bind]
    · have hp : partialAt p (x.eval m) = .ok (p * (x.eval m)⁻¹) := by
        simp [partialAt, invert, hx]
      rw [hp]
      simp only [Bind.bind, Except.bind, ih, nonzero_cons, hx, ne_eq, not_false_eq_true,
        true_and, List.map_cons]
      split
      · congr 1
        apply Array.toList_inj.mp
        simp
      · rfl

theorem partials_eval (m : Memory) (xs : Array Term) :
    let fs := xs.map (Term.eval m)
    let p := fs.foldl (· * ·) 1
    (do
      let parts ← mapExceptArray (partialAt p) fs
      pure (parts.foldl (· + ·) 0) : Except Fault FrR) =
      if nonzero m xs.toList then .ok ((derivative xs.toList).eval m) else .error inverseFault := by
  simp only [mapExceptArray, Array.toList_map, partials_go]
  split
  · next h =>
    simp only [Array.empty_append, Bind.bind, Except.bind, pure, Except.pure]
    rw [← Array.foldl_toList, List.toList_toArray, ← List.sum_eq_foldl, List.sum_map_mul_left,
      product_fold, derivative_eval m _ h]
  · rfl

#assert_axioms derivative_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms partials_eval [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct.Structured

