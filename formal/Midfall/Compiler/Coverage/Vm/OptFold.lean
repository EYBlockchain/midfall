import Midfall.Compiler.Coverage.Vm.OptFactors

/-! Regrouping sums, products and fifth powers preserves the polynomial and respects the gate size bound. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Tuned

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Optimized
open Vm.Execution (Expr Stmt Block Value Values Locals Machine Cells Code Opcode modulus)
open Direct (Build Layout num word Slot)
open Direct.Structured (Bindings Output)
open Optimized.Emit (Stats Draft Generated Search)
open Syntax.Access (OptimizerInput)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {b : Build} {k : Bool} {opts : Options} {fs : Block} {cs : Source.Table}
  {st : Stats} {g : Generated} {d n i j p q : Nat} {e x y : Expr}
  {es : List Expr} {z : Formula} {s t u : Draft}

open Formal (form scalar)

variable {a a' : Coeff} {z₁ z₂ : Formula} {xs ys ts : List Formula}
  {l : Slot} {v : FrR}

open Qvm (nodes)

theorem prefix_sum (h : Original b (z :: xs)) :
    genuine b (xs.foldl Direct.Expr.sum z) ∧
    nodes (xs.foldl Direct.Expr.sum z) + 1 = mass (z :: xs) ∧
    value b (xs.foldl Direct.Expr.sum z) = total b (z :: xs) := by
  induction xs generalizing z with
  | nil => simp [total,original_cons.mp h |>.1]
  | cons y ys ih =>
    obtain ⟨hz,hy,hs⟩ := (show genuine b z ∧ genuine b y ∧ Original b ys from by simpa using h)
    obtain ⟨hg,hm,he⟩ := ih (z := .sum z y) (original_cons.mpr ⟨genuine.sum.mpr ⟨hz,hy⟩,hs⟩)
    simp only [List.foldl_cons,he,hm]
    exact ⟨hg,by simp only [mass_cons,nodes]; omega,by simp [total,value,add_assoc]⟩

theorem fold_factors (h : Original b (z :: xs)) :
    genuine b (xs.foldl Direct.Expr.product z) ∧
    value b (xs.foldl Direct.Expr.product z) = times b (z :: xs) := by
  induction xs generalizing z with
  | nil => simp [times,original_cons.mp h |>.1]
  | cons y ys ih =>
    obtain ⟨hz,hy,hs⟩ := (show genuine b z ∧ genuine b y ∧ Original b ys from by simpa using h)
    obtain ⟨hg,he⟩ := ih (z := .product z y)
      (original_cons.mpr ⟨genuine.product.mpr ⟨hz,hy⟩,hs⟩)
    rw [List.foldl_cons,he]
    exact ⟨hg,by simp [times,value,mul_assoc]⟩

theorem product_ok (h : Original b xs) :
    genuine b (productOf xs) ∧ value b (productOf xs) = times b xs := by
  cases xs with
  | nil => exact ⟨genuine.constant _ _,by simp [productOf,value,times]⟩
  | cons x xs => exact fold_factors h

theorem fifth_ok (hz : genuine b z) (h : fifthPower z = some z₁) :
    genuine b z₁ ∧ nodes z₁ < nodes z ∧ value b z = value b z₁ ^ 5 := by
  have hp := factors_ok hz
  unfold fifthPower at h
  generalize factors z = pair at h hp
  obtain ⟨c,us⟩ := pair
  dsimp only at h hp
  split at h
  · split at h
    · rename_i hq
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hq
      obtain rfl := Option.some.inj h
      simp only [original_cons,mass_cons,mass_nil] at hp
      refine ⟨hp.1.1,by omega,?_⟩
      rw [hp.2.2]
      simp only [times,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Formal.scalar_one]
      ring
    · contradiction
  · contradiction

#assert_axioms prefix_sum [propext, Classical.choice, Quot.sound] native []
#assert_axioms fold_factors [propext, Classical.choice, Quot.sound] native []
#assert_axioms product_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms fifth_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
