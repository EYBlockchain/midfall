import Midfall.Compiler.Coverage.Flow.AccessBatchPack
import Midfall.Compiler.Coverage.Flow.AccessPairEnd

/-! The accumulator branch preserves outer names and the final pairing terminates under the same helper checks. -/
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

theorem both (hw : BatchSpace z) (hl : Locals z xs) :
    Runs key boundary fs xs h
      (Batch.mix z.right z.result.rhs ++ Batch.mix z.left z.result.lhs) (Held xs) 60 := by
  apply Runs.append (mix hw hl hw.rhs hw.pair.rhs) (m := 48) _ (by decide)
    (by change 5 + 48 ≤ 60; decide)
  intro ys k hy
  exact (mix hw (hl.kept hy) hw.lhs hw.pair.lhs).weaken (fun _ _ hz => hy.trans hz) le_rfl

theorem batch (hw : BatchSpace z) (hs : "success" ∈ keys xs) (hr : "r" ∈ keys xs) :
    Exec key boundary fs xs h (.block (Batch.block z)) (Same xs) 75 := by
  apply Syntax.Access.block (zs := [Batch.alphaName,"batch_ptr"])
  rw [Batch.block]
  apply Runs.keeping (pack hw) (n := 67) _ (by decide) (by change 7 + 67 ≤ 74; decide)
  intro k
  apply Runs.append (challenge hw hs hr) (m := 60) _ (by decide)
    (by change 2 + 60 ≤ 67; decide)
  rintro ys m ⟨hl,hy⟩
  exact (both hw hl).weaken (fun _ _ hz => hz.1.trans hy) le_rfl

theorem batched (hw : BatchSpace z) (hf : Fails key fs) (hc : Checked fs z.result)
    (hs : "success" ∈ keys xs) (hr : "r" ∈ keys xs) (hd : 84 ≤ d) :
    Runs key boundary fs xs h (Batch.program z ++ Final.finish z.result) Stops d := by
  rw [Batch.program,List.cons_append]
  apply Runs.cost (m := 84) _ hd
  apply Exec.cons ((batch hw hs hr).cost (by decide))
  intro ys k hy
  exact plain hw.pair hf hc (by rw [show keys ys = keys xs from hy]; exact hs) le_rfl

#assert_axioms both [propext, Classical.choice, Quot.sound] native []
#assert_axioms batch [propext, Classical.choice, Quot.sound] native []
#assert_axioms batched [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
