import Midfall.Compiler.Coverage.Vm.OptBody

/-! The selected optimized Direct emission passes the actual arithmetic validator. Both compact and ordinary branches have enough fuel for every advertised option. -/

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

variable {l : Vm.Plan} {B : Bindings} {O : Output} {fuel : Nat}

theorem verify_realized (hi : Writes.Image l B b)
    (hs : Direct.Structured.Supported b B O) (ho : OptimizerInput b fs)
    (ht : Writes.Suitable l B O)
    (he : fs = (Callback.weighted b.layout O.terms.toList).map Direct.Write.emit)
    (hr : Realized b fs g) (hf : 132000 ≤ fuel) :
    Optimized.verify fuel b B O g.body = true := by
  obtain ⟨k,es,hg,ha⟩ := hr
  have h : Script.Geometry l b B O fs := ⟨hi,hs,ho⟩
  obtain ⟨ys,hy,hm,hu⟩ := Script.bodyRun h ht he ha
  have hx : Optimized.simulate fuel b B g.body = some ys := by
    rw [Optimized.simulate,hg,hu _ hf]
  exact Optimized.verify_iff.mpr ⟨ys,hs,Script.covers_all h,hx,hy,hm⟩

theorem verify (hi : Writes.Image l B b)
    (hs : Direct.Structured.Supported b B O) (ho : OptimizerInput b fs)
    (ht : Writes.Suitable l B O)
    (he : fs = (Callback.weighted b.layout O.terms.toList).map Direct.Write.emit)
    (hp : options opts) (hr : Emit.translate b cs fs opts = some g) (hf : 132000 ≤ fuel) :
    Optimized.verify fuel b B O g.body = true :=
  verify_realized hi hs ho ht he (realized ho hi.scratch hp hr) hf

theorem generate_verified (hi : Writes.Image l B b)
    (hs : Direct.Structured.Supported b B O) (ho : OptimizerInput b fs)
    (ht : Writes.Suitable l B O)
    (he : fs = (Callback.weighted b.layout O.terms.toList).map Direct.Write.emit)
    (hp : options opts) (hf : 132000 ≤ fuel) (cs : Source.Table) :
    ∃ g, Emit.translate b cs fs opts = some g ∧ Shape b fs g ∧
      Optimized.verify fuel b B O g.body = true := by
  obtain ⟨g,hr⟩ := translate b cs fs opts
  have hg := realized ho hi.scratch hp hr
  exact ⟨g,hr,hg.shape ho,verify_realized hi hs ho ht he hg hf⟩

#assert_axioms verify_realized [propext, Classical.choice, Quot.sound] native []
#assert_axioms verify [propext, Classical.choice, Quot.sound] native []
#assert_axioms generate_verified [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
