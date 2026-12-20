import Midfall.Compiler.Coverage.Flow.AccessCallWords

/-! The pinned response contains at most 128 selectors. A zero count omits the copy loop. -/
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

theorem callWalk (hw : CallSpace w) :
    Iter key boundary fs (counting w xs 0) h (Evaluator.test w.count)
      Evaluator.next (copySelector w) (Keep (counting w xs w.count)) 162 := by
  have hn := hw.count
  apply Iter.cost (d := 32+w.count+1) _ (by omega)
  apply Iter.walk (d := 32) (j := w.count) (fun i => Keep (counting w xs i))
    (fun i => Keep (counting w xs i))
  · intro i hi ys k hy
    unfold Keep at hy
    rw [hy]
    refine ⟨1,?_,by decide⟩
    simpa only [ite_eq_left hi] using
      callTest (key := key) (fs := fs) (xs := xs) (h := k) hi.le hn
  · intro i hi ys k hy
    unfold Keep at hy
    rw [hy]
    exact callCopy hw hi
  · intro i hi ys k hy
    unfold Keep at hy
    rw [hy]
    exact callNext
  · intro ys k hy
    unfold Keep at hy
    rw [hy]
    refine ⟨?_,rfl⟩
    simpa only [ite_eq_right (Nat.lt_irrefl w.count)] using
      callTest (key := key) (fs := fs) (xs := xs) (h := k) (Nat.le_refl w.count) hn
  · rfl

theorem callLoop (hw : CallSpace w) :
    Runs key boundary fs (returned w xs) h
      (Evaluator.copyWords w.count (Evaluator.slot w) (Evaluator.compact Evaluator.pointer))
      (Keep (returned w xs)) 164 := by
  rw [Evaluator.copyWords]
  split
  · exact (Runs.nil rfl).cost (by decide)
  apply Exec.one _ (by decide)
  apply Exec.loop (after := Keep (counting w xs 0))
    (localPost := Keep (counting w xs w.count))
  · exact (Exec.fixed (.num 0 (by decide))).one (by decide)
  · intro ys k hy
    unfold Keep at hy
    rw [hy]
    exact callWalk hw
  · intro ys k hy
    unfold Keep at hy
    rw [hy]
    exact restore_append _ [("q_i",.number (word w.count))]

theorem callUnpack (hw : CallSpace w) (hd : 165 ≤ d) :
    Runs key boundary fs (returned w xs) h (Evaluator.unpack Evaluator.literals w)
      (Keep (returned w xs)) d := by
  apply Runs.cost (m := 165) _ hd
  rw [Evaluator.unpack,List.singleton_append]
  apply Exec.thenKeep (expectedWord hw (by decide))
  exact fun _ => callLoop hw

#assert_axioms callWalk [propext, Classical.choice, Quot.sound] native []
#assert_axioms callLoop [propext, Classical.choice, Quot.sound] native []
#assert_axioms callUnpack [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
