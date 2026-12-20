import Midfall.Compiler.Coverage.Flow.AccessCallGuards
import Midfall.Compiler.Coverage.Flow.AccessCallLoop

/-! The pinned call and output-copy loop leave all outer abstract locals unchanged. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open YulSemantics (hoist)
open Permissions Syntax.Access
open Direct (num word)

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

namespace ClosingAccess

variable {key : Option (List UInt8)} {fs parent : Funs} {xs ys : Vars} {h k : Heap}
    {x : String} {a c e : E} {b whole : Body} {v u : Value} {p q i j n m d : Nat}
    {post : Vars → Heap → Prop} {l : Final.Layout} {z : Batch.Layout}
    {plan : Vm.Plan}

variable {w : Evaluator.Ports} {pin : Evaluator.Pin}

theorem callBody (hw : CallSpace w) (hf : Fails key fs)
    (he : "quotientEvaluator" ∈ keys xs) :
    Runs key boundary fs xs h (Evaluator.callBody Evaluator.literals w (some pin))
      (Keep (returned w xs)) 170 := by
  rw [Evaluator.callBody,Evaluator.receiveBody,Evaluator.pinnedCode]
  simp only [List.cons_append,List.nil_append]
  apply Exec.thenKeep (Exec.fixed (Atom.num w.output (by decide)))
  intro k
  apply Exec.thenKeep (requireCall hf Evaluator.mismatch (callPin he).single (by decide))
  intro k
  apply Exec.thenKeep (requireCall hf Evaluator.invalid (callInvoke hw he) (by decide))
  intro k
  apply Exec.thenKeep (requireCall hf Evaluator.invalid callSize.single (by decide))
  intro k
  apply Exec.thenKeep (requireCall hf Evaluator.invalid (callMagic hw).single (by decide))
  exact fun _ => callUnpack hw le_rfl

theorem callBlock (hw : CallSpace w) (hf : Fails key fs)
    (he : "quotientEvaluator" ∈ keys xs) :
    Exec key boundary fs xs h (.block (Evaluator.callBody Evaluator.literals w (some pin)))
      (Keep xs) 171 := by
  have hh : hoist evm (Evaluator.callBody Evaluator.literals w (some pin)) = [] := by
    by_cases hz : w.count = 0 <;>
      simp only [Evaluator.callBody,Evaluator.pinnedCode,Evaluator.receiveBody,Evaluator.unpack,
        Evaluator.copyWords,hz,↓reduceIte] <;> rfl
  apply Exec.block (after := Keep (returned w xs))
  · rw [hh]
    exact callBody hw hf.push he
  · intro ys k hy
    unfold Keep at hy
    rw [hy]
    exact restore_append _ [("q_out",.number (word w.output))]

theorem caller {ext : Midfall.Generator.QuotientExternal}
    (hw : CallSpace (Evaluator.ports plan ext)) (hf : Fails key fs)
    (he : "quotientEvaluator" ∈ keys xs) :
    Runs key boundary fs xs h (Evaluator.caller plan ext (some pin)) (Keep xs) 172 :=
  (callBlock hw hf he).one (by decide)

#assert_axioms callBody [propext, Classical.choice, Quot.sound] native []
#assert_axioms callBlock [propext, Classical.choice, Quot.sound] native []
#assert_axioms caller [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
