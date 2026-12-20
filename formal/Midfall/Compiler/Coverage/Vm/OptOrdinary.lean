import Midfall.Compiler.Coverage.Vm.OptRows
import Midfall.Compiler.Coverage.Domain

/-! Ordinary optimized generation produces the exact requested body and aligns its gate derivations in native order. -/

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

theorem ordinary_step (h0 : b.layout.stackWords = 0) (ho : options opts) :
    Step b false (fun (r,i) => Emit.identity b opts r i) (Tidy b) Draft.stats := by
  intro s t r i d hs hg hr
  change (Emit.identity b opts r i).run s = some (d,t) at hr
  unfold Emit.identity at hr
  obtain ⟨x,u,hx,hr⟩ := bindRun hr
  obtain ⟨rfl,rfl⟩ := pureRun hr
  obtain ⟨hu,hp,he⟩ := hs.lower h0 ho (fun _ hl => ⟨r,hg,hl⟩) hx
  exact ⟨hu,hp.power,hp.dot,x,rfl,he⟩

theorem ordinary (h0 : b.layout.stackWords = 0) (ho : options opts)
    (hr : Emit.generate b opts fs = some g) : Realized b fs g := by
  unfold Emit.generate at hr
  obtain ⟨⟨defs,t⟩,hd,hg⟩ := Option.bind_eq_some_iff.mp hr
  obtain rfl := Option.some.inj hg
  obtain ⟨ht,_,_,es,rfl,ha⟩ :=
    Step.all (ordinary_step h0 ho) (Tidy.start b) (rows := b.gs) (i := 0)
      (fun r hr => hr) hd
  refine ⟨false,es,?_,ha⟩
  have hh : Emit.helpers b t.stats = helpers b false t.stats := by
    rw [Emit.helpers,ht.stats]
    rfl
  dsimp only
  rw [hh,ht.clean,List.append_nil]
  rfl

#assert_axioms ordinary_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms ordinary [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
