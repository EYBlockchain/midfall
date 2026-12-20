import Midfall.Compiler.Opening.Expressions

/-!
A symbolic Montgomery inversion on nonempty or empty factor lists. A
single inverse of the full product suffices for the backward walk. The
nonzero condition is exactly the call guard, not an input assumption.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions

open Midfall.Lowering (FrR)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times)


def product (xs : List Term) : Term := xs.foldl times (.lit 1)

def recover (q : Term) : Term → List Term → Term × List Term
  | _,[] => (q,[])
  | a,x::xs =>
    let tail := recover q (times a x) xs
    (times tail.1 x, times tail.1 a :: tail.2)

def batch (xs : List Term) (q : Term) : List Term := (recover q (.lit 1) xs).2

def values (m : Memory) (xs : List Term) := xs.map (Term.eval m)

theorem fold_product (m : Memory) (xs : List Term) (a : Term) :
    (xs.foldl times a).eval m = a.eval m * (values m xs).prod := by
  induction xs generalizing a with
  | nil => simp [values]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,Vm.Execution.times_eval,mul_assoc]
    simp only [values,List.map_cons,List.prod_cons]

theorem product_eval (m : Memory) (xs : List Term) :
    (product xs).eval m = (values m xs).prod := by
  rw [product,fold_product,Term.eval,one_mul]

theorem recover_value (m : Memory) (xs : List Term) (a q : Term)
    (hq : q.eval m = ((xs.foldl times a).eval m)⁻¹)
    (hn : (xs.foldl times a).eval m ≠ 0) :
    (recover q a xs).1.eval m = (a.eval m)⁻¹ ∧
      values m (recover q a xs).2 = (values m xs).map Inv.inv := by
  induction xs generalizing a with
  | nil => exact ⟨hq,rfl⟩
  | cons x xs ih =>
    rw [List.foldl_cons] at hq hn
    obtain ⟨ha,hs⟩ := ih (times a x) hq hn
    rw [fold_product,Vm.Execution.times_eval] at hn
    have hax := left_ne_zero_of_mul hn
    have hac := left_ne_zero_of_mul hax
    have hxc := right_ne_zero_of_mul hax
    rw [recover]
    dsimp only
    constructor
    · rw [Vm.Execution.times_eval,ha,Vm.Execution.times_eval,mul_inv]
      rw [mul_assoc,inv_mul_cancel₀ hxc,mul_one]
    · rw [values,List.map_cons,Vm.Execution.times_eval,ha,Vm.Execution.times_eval,
        mul_inv_rev,mul_assoc,inv_mul_cancel₀ hac,mul_one]
      simp only [values] at hs
      rw [hs,values,List.map_cons,List.map_cons]

theorem batch_value (m : Memory) (xs : List Term) (q : Term)
    (hq : q.eval m = ((product xs).eval m)⁻¹)
    (hn : (product xs).eval m ≠ 0) :
    values m (batch xs q) = (values m xs).map Inv.inv :=
  (recover_value m xs (.lit 1) q hq hn).2

#assert_axioms batch_value [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
