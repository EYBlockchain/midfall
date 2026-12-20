import Midfall.Compiler.Coverage.Flow.AccessPairFrame

/-! Verify both branches of the pairing helper and resolve the exact declaration checked by the generator. -/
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

theorem tail (hw : Pair l) (hf : Fails key fs) :
    Runs key boundary fs (frame l v u) h Final.tail (fun _ _ => True) 48 := by
  rw [Final.tail]
  apply Exec.thenSet (sizeFlag ret_mem 32 (by decide))
  intro first
  apply Exec.thenExact (guardFlag hf (ret_mem (l := l) (v := v) (u := first)) _ (by decide))
  apply Exec.thenSet (answerFlag (v := v) (u := first) hw (by decide))
  intro last
  apply Exec.thenExact (guardFlag hf (ret_mem (l := l) (v := v) (u := last)) _ (by decide))
  exact (Exec.assign (Atom.num 1 (n := 42) (by decide)) (fun _ _ _ => trivial)).one (by decide)

theorem precompile (hw : Pair l) (hf : Fails key fs) :
    Runs key boundary fs (frame l v v) h
      (Final.moves l ++ (.assign ["ret"] Final.static :: Final.tail)) (fun _ _ => True) 64 := by
  apply Runs.keeping (moves hw) (n := 49) _ (by decide) (by change 4 + 49 ≤ _; decide)
  intro k
  apply Exec.thenKeep (dispatch Yul.pairingTwoPairGasScheduled 15
    (scratch (by decide)) (scratch (by decide)) hw.scratch
    (hw.scratch.prefix (m := 32) (by decide)) (by decide) (by decide) (by decide))
  intro m
  exact tail (v := v) (u := .unknown) hw hf

theorem helper (hw : Pair l) (hf : Fails key fs) :
    Allowed key fs (params l v (.number 0)) h (Final.helper l) 68 := by
  rw [Final.helper_split,Final.init,List.cons_append,List.cons_append,List.cons_append,
    List.nil_append]
  apply before (Exec.setOne (Atom.var (v := v) rfl (by decide)))
  have he : Free key boundary fs (params l v v) h (.builtin .iszero [.var "ret"]) 65 :=
    Free.one (n := 4) rfl (Atom.var (v := v) rfl (by decide)).free (by decide) (by decide)
  apply leave_then he (by decide)
  apply Exec.thenExact (Exec.introOne (Atom.num _ (by decide)))
  exact precompile hw hf

theorem resolved (hw : Pair l) (hf : Fails key parent) (hd : 69 ≤ d)
    (hr : Resolves fs "ec_pairing" (Final.declaration l ExternalCalls.none ExternalGas.any) parent) :
    Finishes (applyFun (engine key boundary d) fs "ec_pairing"
      [v,.number (word l.rhs),.number (word l.lhs)] h) Single :=
  call_allowed hr (x := "ret") rfl (helper (v := v) hw hf.push) hd

#assert_axioms tail [propext, Classical.choice, Quot.sound] native []
#assert_axioms precompile [propext, Classical.choice, Quot.sound] native []
#assert_axioms helper [propext, Classical.choice, Quot.sound] native []
#assert_axioms resolved [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
