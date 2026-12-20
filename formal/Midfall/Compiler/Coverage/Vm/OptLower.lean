import Midfall.Compiler.Coverage.Vm.OptSearch

/-! Every successful ordinary gate lowering preserves its polynomial and maintains the contiguous-view invariant across all recursive searches. -/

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

theorem Tidy.lower (h : Tidy b s) (h0 : b.layout.stackWords = 0)
    (ho : options opts) (hz : genuine b z)
    (hr : (Emit.lower b opts z).run s = some (e,t)) :
    Tidy b t ∧ Progress s t ∧ Derives b false t.stats (nodes z) e (value b z) := by
  induction z using Emit.lower.induct generalizing e s t with
  | case1 x y hx hy =>
    rw [Emit.lower.eq_1] at hr
    rcases orRun hr with hh|hh
    · exact h.optimizedSum h0 ho hz hh
    · obtain ⟨e₁,t₁,h₁,hh⟩ := bindRun hh
      obtain ⟨e₂,t₂,h₂,hh⟩ := bindRun hh
      obtain ⟨rfl,rfl⟩ := pureRun hh
      obtain ⟨hg₁,hg₂⟩ := genuine.sum.mp hz
      obtain ⟨hu₁,hp₁,he₁⟩ := hx h hg₁ h₁
      obtain ⟨hu₂,hp₂,he₂⟩ := hy hu₁ hg₂ h₂
      refine ⟨hu₂,hp₁.trans hp₂,?_⟩
      rw [nodes,value,add_assoc,Nat.add_comm 1]
      exact .plus ((he₁.extend hp₂.power hp₂.dot).mono (by omega)) (he₂.mono (by omega))
  | case2 c y hy =>
    rw [Emit.lower.eq_2] at hr
    obtain ⟨hu,hp,he⟩ := hy h (genuine.product.mp hz).2 hr
    refine ⟨hu,hp,?_⟩
    rw [nodes,value,value,one_mul]
    exact he.mono (by omega)
  | case3 x c hc hx =>
    rw [Emit.lower.eq_3 _ _ _ _ hc] at hr
    obtain ⟨hu,hp,he⟩ := hx h (genuine.product.mp hz).1 hr
    refine ⟨hu,hp,?_⟩
    rw [nodes,value,value,mul_one]
    exact he.mono (by omega)
  | case4 x y h₁ h₂ hx hy =>
    rw [Emit.lower.eq_4 _ _ _ _ h₁ h₂] at hr
    rcases orRun hr with hh|hh
    · exact h.asPower hz hh
    · obtain ⟨e₁,t₁,hx',hh⟩ := bindRun hh
      obtain ⟨e₂,t₂,hy',hh⟩ := bindRun hh
      obtain ⟨rfl,rfl⟩ := pureRun hh
      obtain ⟨hg₁,hg₂⟩ := genuine.product.mp hz
      obtain ⟨hu₁,hp₁,he₁⟩ := hx h hg₁ hx'
      obtain ⟨hu₂,hp₂,he₂⟩ := hy hu₁ hg₂ hy'
      refine ⟨hu₂,hp₁.trans hp₂,?_⟩
      rw [nodes,value,add_assoc,Nat.add_comm 1]
      exact .mul ((he₁.extend hp₂.power hp₂.dot).mono (by omega)) (he₂.mono (by omega))
  | case5 x hx =>
    rw [Emit.lower.eq_5] at hr
    obtain ⟨e₁,t₁,hx',hr⟩ := bindRun hr
    obtain ⟨rfl,rfl⟩ := pureRun hr
    obtain ⟨hu,hp,he⟩ := hx h hz hx'
    refine ⟨hu,hp,?_⟩
    rw [nodes,value,Nat.add_comm]
    exact .neg he
  | case6 x h₁ h₂ h₃ h₄ h₅ =>
    rw [Emit.lower.eq_6 _ _ _ h₁ h₂ h₃ h₄ h₅] at hr
    obtain ⟨rfl,rfl⟩ := pureRun hr
    exact ⟨h,.refl _,plain hz⟩

#assert_axioms Tidy.lower [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
