import Midfall.Compiler.Coverage.Flow.AccessCallSpace

/-! One iteration of the external selector copy advances the index by one and both addresses by 32. -/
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

def counting (w : Evaluator.Ports) (xs : Vars) (i : Nat) : Vars :=
  ("q_i", .number (word i)) :: returned w xs

theorem callIdx (hd : 5 ≤ d) :
    Atom key boundary fs (counting w xs i) h Evaluator.idx (.number (word (32*i))) d := by
  apply Atom.binary (n := 2) (.num 5 (by decide)) (.var (v := .number (word i)) rfl (by decide))
    (by decide) _ hd
  change done [Value.number (word i <<< (word 5).toNat)] h = _
  rw [Evaluator.word_shift]

theorem callSource :
    Atom key boundary fs (counting w xs i) h (Evaluator.compact Evaluator.pointer)
      (.number (word (w.output + (64 + 32*i)))) 12 := by
  exact Atom.plus (n := 9) (.var rfl (by decide))
    (Atom.plus (n := 5) (.num 64 (by decide)) (callIdx le_rfl) (by decide) (by decide))
    (by decide) (by decide)

theorem callDest :
    Atom key boundary fs (counting w xs i) h (Evaluator.slot w)
      (.number (word (w.selectors + 32*i))) 12 :=
  Atom.plus (n := 5) (.num _ (by decide)) (callIdx le_rfl) (by decide) (by decide)

def copySelector (w : Evaluator.Ports) : Body :=
  [Evaluator.copyOne (Evaluator.slot w) (Evaluator.compact Evaluator.pointer)]

theorem callCopy (hw : CallSpace w) (hi : i < w.count) :
    Exec key boundary fs (counting w xs i) h (.block (copySelector w))
      (Keep (counting w xs i)) 32 := by
  apply Exec.block (after := Keep (counting w xs i))
  · exact (copyWord callDest callSource (hw.selectors.inside (by omega))
      (hw.receive.inside (by rw [hw.width]; omega)) (by decide)).one (by decide)
  · intro ys _ hy
    unfold Keep at hy
    rw [hy]
    simp [Keep,restore]

theorem callNext :
    Exec key boundary fs (counting w xs i) h (.block Evaluator.next)
      (Keep (counting w xs (i+1))) 32 := by
  apply Exec.block (after := Keep (counting w xs (i+1)))
  · exact (Exec.update (Atom.plus (n := 2) (p := i)
      (.var rfl (by decide)) (.num 1 (by decide)) (by decide) (by decide))).one (by decide)
  · intro ys _ hy
    unfold Keep at hy
    rw [hy]
    simp [Keep,restore,counting]

theorem callTest (hi : i ≤ w.count) (hn : w.count ≤ 128) :
    Atom key boundary fs (counting w xs i) h (Evaluator.test w.count)
      (.number (if i < w.count then 1 else 0)) 32 :=
  Atom.lt (n := 2) (.var rfl (by decide)) (.num _ (by decide))
    (by decide) (by omega) (by omega) (by decide)

#assert_axioms callIdx [propext, Classical.choice, Quot.sound] native []
#assert_axioms callSource [propext, Classical.choice, Quot.sound] native []
#assert_axioms callDest [propext, Classical.choice, Quot.sound] native []
#assert_axioms callCopy [propext, Classical.choice, Quot.sound] native []
#assert_axioms callNext [propext, Classical.choice, Quot.sound] native []
#assert_axioms callTest [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
