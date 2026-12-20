import Midfall.Compiler.Coverage.Vm.OptPlain

/-! Flattening and factorization preserve formal polynomial values and cannot increase the node budget including the connecting operations. -/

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

def mass (xs : List Formula) := (xs.map fun z => nodes z + 1).sum

@[simp] theorem mass_nil : mass [] = 0 := rfl

@[simp] theorem mass_cons : mass (z :: xs) = nodes z + 1 + mass xs := by
  simp [mass]

@[simp] theorem mass_append : mass (xs ++ ys) = mass xs + mass ys := by
  simp [mass]

theorem mass_pos (h : 0 < xs.length) : 2 ≤ mass xs := by
  cases xs with
  | nil => contradiction
  | cons z xs => rw [mass_cons]; have := nodes_pos z; omega

theorem mass_le (hz : z ∈ xs) : nodes z + 1 ≤ mass xs := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hz
  rw [mass_append,mass_cons]
  omega

def Original (b : Build) (xs : List Formula) := ∀ z ∈ xs, genuine b z

@[simp] theorem original_nil : Original b [] := by simp [Original]

@[simp] theorem original_cons :
    Original b (z :: xs) ↔ genuine b z ∧ Original b xs := by
  simp [Original]

@[simp] theorem original_append :
    Original b (xs ++ ys) ↔ Original b xs ∧ Original b ys := by
  simp only [Original,List.forall_mem_append]

noncomputable def total (b : Build) (xs : List Formula) := (xs.map (value b)).sum

noncomputable def times (b : Build) (xs : List Formula) := (xs.map (value b)).prod

@[simp] theorem total_append : total b (xs ++ ys) = total b xs + total b ys := by
  simp [total]

@[simp] theorem times_append : times b (xs ++ ys) = times b xs * times b ys := by
  simp [times]

theorem factors_ok (hz : genuine b z) :
    Original b (factors z).2 ∧ mass (factors z).2 ≤ nodes z + 1 ∧
      value b z = scalar (factors z).1 * times b (factors z).2 := by
  induction z with
  | constant | simpleSelector | slot | sum =>
    simp [factors,value,mass,nodes,times,hz]
  | negated z ih =>
    obtain ⟨h,hb,he⟩ := ih hz
    simp only [factors,value,nodes,Formal.scalar_neg,he,neg_mul]
    exact ⟨h,by omega,trivial⟩
  | product x y hx hy =>
    obtain ⟨h₁,h₂⟩ := genuine.product.mp hz
    obtain ⟨p,hp,ep⟩ := hx h₁
    obtain ⟨q,hq,eq⟩ := hy h₂
    simp only [factors,value,nodes,original_append,mass_append,Formal.scalar_mul,times_append,ep,eq]
    exact ⟨⟨p,q⟩,by omega,by ac_rfl⟩

theorem sums_ok (hz : genuine b z) :
    Original b (sumTerms z) ∧ mass (sumTerms z) ≤ nodes z + 1 ∧
      total b (sumTerms z) = value b z := by
  induction z with
  | constant c =>
    by_cases h : c = 0
    · simp [sumTerms,h,mass,total,value]
    · simp [sumTerms,h,hz,mass,total,value]
  | simpleSelector | slot | negated | product =>
    simp [sumTerms,mass,total,value,hz]
  | sum x y hx hy =>
    obtain ⟨h₁,h₂⟩ := genuine.sum.mp hz
    obtain ⟨p,hp,ep⟩ := hx h₁
    obtain ⟨q,hq,eq⟩ := hy h₂
    simp only [sumTerms,value,nodes,original_append,mass_append,total_append,ep,eq]
    exact ⟨⟨p,q⟩,by omega,trivial⟩

#assert_axioms mass_nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms mass_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms mass_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms mass_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms mass_le [propext, Classical.choice, Quot.sound] native []
#assert_axioms original_nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms original_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms original_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms total_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms times_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms factors_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms sums_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
