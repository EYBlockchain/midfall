import Midfall.Compiler.Coverage.Flow.AccessCallSpace

/-! The pin, status, length and magic guards may all reject. The call forgets its whole output range. -/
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

theorem callTarget (he : "quotientEvaluator" ∈ keys xs) (hd : 1 ≤ d) :
    Free key boundary fs (returned w xs) h Evaluator.target d :=
  Free.var (List.mem_cons_of_mem _ he) hd

theorem callPin (he : "quotientEvaluator" ∈ keys xs) :
    Free key boundary fs (returned w xs) h (Evaluator.freshCode Evaluator.literals pin) 16 := by
  exact Free.two (n := 12) rfl
    (Free.two (n := 5) rfl
      (Free.one (n := 2) rfl (callTarget he (by decide)) (by decide) (by decide))
      (Atom.num pin.1 (by decide)).free (by decide) (by decide))
    (Free.two (n := 5) rfl
      (Free.one (n := 2) rfl (callTarget he (by decide)) (by decide) (by decide))
      (Atom.num pin.2.toNat (by decide)).free (by decide) (by decide))
    (by decide) (by decide)

theorem callSize :
    Free key boundary fs (returned w xs) h (Evaluator.sizeOK w) 16 := by
  have ha : Atom key boundary fs (returned w xs) h (.builtin .returndatasize []) .unknown 3 :=
    Atom.builtin (n := 1) (by decide) .nil rfl (by decide)
  exact Free.two rfl ha.free (Atom.num w.outputLen (by decide)).free (by decide) (by decide)

theorem callMagic (hw : CallSpace w) :
    Free key boundary fs (returned w xs) h (Evaluator.magicOK w) 16 :=
  Free.two (n := 8) rfl (Atom.load (outWord (d := 2) (by decide)) (by decide)
    (hw.receive.prefix (by rw [hw.width]; omega)).load (by decide)).free
    (Atom.num w.magic (by decide)).free (by decide) (by decide)

theorem callInvoke (hw : CallSpace w) (he : "quotientEvaluator" ∈ keys xs) :
    Eval key boundary fs (returned w xs) h (Evaluator.invoke w) Single 16 := by
  have gas : Atom key boundary fs (returned w xs) h (.builtin .gas []) .unknown 5 :=
    Atom.builtin (n := 1) (by decide) .nil rfl (by decide)
  obtain ⟨_,ht⟩ := callTarget (key := key) (fs := fs) (w := w) (h := h) he (d := 5) (by decide)
  exact (Eval.staticcall gas ht (.num _ (by decide)) (.num _ (by decide)) (outWord (by decide))
    (.num _ (by decide)) (by decide) hw.send (hw.receive.range (by rw [hw.width]; omega))
    (d := 16) (by decide)).weaken (fun _ _ hv => ⟨.unknown,hv.1⟩) le_rfl

theorem requireCall (hf : Fails key fs) (err : Nat) (he : Eval key boundary fs xs h e Single 16)
    (hd : 23 ≤ d) :
    Exec key boundary fs xs h (Evaluator.requireValue e (num err)) (Keep xs) d := by
  apply Exec.cost (d := 23) _ hd
  exact Exec.reject ((Eval.one rfl he (by decide)).cost (by decide))
    (fun _ => hf.block _ le_rfl)

#assert_axioms callTarget [propext, Classical.choice, Quot.sound] native []
#assert_axioms callPin [propext, Classical.choice, Quot.sound] native []
#assert_axioms callSize [propext, Classical.choice, Quot.sound] native []
#assert_axioms callMagic [propext, Classical.choice, Quot.sound] native []
#assert_axioms callInvoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms requireCall [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
