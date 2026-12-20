import Midfall.Compiler.Coverage.Vm.OptZero

/-! Every selected ordinary view is contiguous. A product table requires newly allocated scratch and therefore cannot be selected on a typed Direct plan. -/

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

variable {xs ys : List Formula} {ls rs : List Limb}

theorem Tidy.directView (h : Tidy b s) (h0 : b.layout.stackWords = 0)
    (hr : (Emit.directView b xs).run s = some (p,t)) :
    Tidy b t ∧ Progress s t ∧ Emit.contiguous b xs = some p := by
  rw [Emit.directView,StateT.run_bind,StateT.run_get,pure_bind] at hr
  dsimp only at hr
  split at hr
  · rename_i q hq
    obtain ⟨ht,hg,rfl⟩ := h.reused hr
    exact ⟨ht,hg,h.located _ _ hq⟩
  · split at hr
    · rename_i q hq
      obtain ⟨ht,hg,rfl⟩ := h.remember hq hr
      exact ⟨ht,hg,hq⟩
    · rw [StateT.run_bind,allocate_none h0] at hr
      contradiction

theorem Tidy.view (h : Tidy b s) (h0 : b.layout.stackWords = 0)
    (hr : (Emit.view b xs).run s = some (p,t)) :
    Tidy b t ∧ Progress s t ∧ Emit.contiguous b xs = some p := by
  rw [Emit.view,StateT.run_bind,StateT.run_get,pure_bind] at hr
  dsimp only at hr
  split at hr
  · rename_i q hq
    obtain ⟨ht,hg,rfl⟩ := h.reused hr
    exact ⟨ht,hg,h.located _ _ hq⟩
  · split at hr
    · obtain ⟨_,_,_,hr⟩ := bindRun hr
      rw [StateT.run_bind,allocate_none h0] at hr
      contradiction
    · exact h.directView h0 hr

theorem Tidy.noProductTable (h : Tidy b s) (h0 : b.layout.stackWords = 0)
    (hr : (Emit.productTable b ls rs).run s = some (p,t)) : False := by
  rw [Emit.productTable,StateT.run_bind,StateT.run_get,pure_bind] at hr
  dsimp only at hr
  rw [h.tables] at hr
  split at hr
  · contradiction
  · obtain ⟨_,_,_,hr⟩ := bindRun hr
    obtain ⟨_,_,_,hr⟩ := bindRun hr
    rw [StateT.run_bind,allocate_none h0] at hr
    contradiction

theorem Tidy.noTableCall (h : Tidy b s) (h0 : b.layout.stackWords = 0)
    {m : Convolution}
    (hr : (Emit.convolutionExpr b m).run s = some (e,t)) : False := by
  rw [Emit.convolutionExpr] at hr
  obtain ⟨_,_,hv,hr⟩ := bindRun hr
  obtain ⟨_,_,he,_⟩ := bindRun hr
  exact (h.view h0 hv).1.noProductTable h0 he

#assert_axioms Tidy.directView [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tidy.view [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tidy.noProductTable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tidy.noTableCall [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
