import Midfall.Compiler.Coverage.Flow.AccessWindow

/-! The pinned caller reserves a return window for the magic word, expected value and selectors. -/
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

/-- The caller needs a 4 KiB floor, stronger than the evaluator's 128-byte floor. -/
structure CallSpace (w : Evaluator.Ports) : Prop where
  send : Range boundary (word w.frameBase).toNat (word w.frameLen).toNat
  receive : Window w.output w.outputLen
  width : w.outputLen = 64 + 32*w.count
  expected : Window w.expected 32
  selectors : Window w.selectors (32*w.count)
  count : w.count ≤ 128

theorem callSpace (hw : w.Fits) (hl : boundary ≤ w.output) (hc : w.count ≤ 128) :
    CallSpace w := by
  obtain ⟨_,hw,ho,he,ht,hq,hs,_⟩ := hw
  change w.frameBase + w.frameLen ≤ 2^256 at he
  refine ⟨?_,?_,hw,?_,?_,hc⟩
  · have hb : boundary ≤ w.frameBase := by omega
    unfold boundary at hl
    exact word_range (.inr (.inr ⟨hb,he⟩)) (by omega) (by omega)
  all_goals unfold Window; omega

def returned (w : Evaluator.Ports) (xs : Vars) : Vars :=
  ("q_out",.number (word w.output)) :: xs

theorem outWord (hd : 1 ≤ d) :
    Atom key boundary fs (returned w xs) h Evaluator.pointer (.number (word w.output)) d :=
  Atom.var rfl hd

theorem copyWord (ha : Atom key boundary fs xs h a (.number (word p)) 12)
    (hc : Atom key boundary fs xs h c (.number (word q)) 12)
    (hp : Window p 32) (hq : Window q 32) (hd : 20 ≤ d) :
    Exec key boundary fs xs h (Evaluator.copyOne a c) (Keep xs) d := by
  apply Exec.cost (d := 20) _ hd
  exact Free.store (n := 16) (ha.cost (by decide)) (Atom.load hc (by decide) hq.load (by decide)).free
    (by decide) (word_address hp.1 hp.2) (by decide)

theorem expectedWord (hw : CallSpace w) (hd : 20 ≤ d) :
    Exec key boundary fs (returned w xs) h
      (Evaluator.copyOne (num w.expected) (Evaluator.second Evaluator.pointer))
      (Keep (returned w xs)) d :=
  copyWord (.num _ (by decide)) (.plus (n := 2) (outWord (by decide)) (.num _ (by decide))
    (by decide) (by decide)) hw.expected (hw.receive.inside (by rw [hw.width]; omega)) hd

#assert_axioms callSpace [propext, Classical.choice, Quot.sound] native []
#assert_axioms outWord [propext, Classical.choice, Quot.sound] native []
#assert_axioms copyWord [propext, Classical.choice, Quot.sound] native []
#assert_axioms expectedWord [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
