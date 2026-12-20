import Midfall.Compiler.Coverage.SyntaxBatchInvoke
import Midfall.Compiler.Coverage.SyntaxTraceScript
import Midfall.Compiler.Coverage.Flow.WeightCode

/-! The generated Lagrange inputs and writes avoid the copied key and respect the memory floor. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

open Direct (num word)
variable {a c f g t : E} {u w : Value} {p q i j z : Nat}
  {post : Vars → Heap → Prop} {ePost : Values → Heap → Prop}

open Weights.Config (omega first weight count stop zero limit publicStop start square squareTest
  squarePost squareBody sweep sweepInit sweepTest sweepBody sweepPost denomExpr weightExpr
  batchArgs conditional invert blind blindTest blindInit blindPost blindBody instanceInit
  instanceTest instancePost instanceBody evaluateInstance save failure)
open Keys (Active)
variable {cell : Cell} {W : Weights.Config} {gp xx xn root common flag suc base : Value}
  {cs : Source.Table} {zs : Vars}


structure Valid (cell : Cell) (W : Weights.Config) : Prop extends Weights.Fits W where
  vkFloor : boundary ≤ W.vk
  xFloor : boundary ≤ W.x
  outFloor : boundary ≤ W.out
  clear : cell.pos + cell.size ≤ W.out

theorem Valid.bounds (hw : Valid cell W) :
    boundary ≤ W.d ∧ W.stop+32 < 2^256 ∧ W.out+192 ≤ W.d ∧ cell.pos+cell.size ≤ W.d := by
  have := hw.clear
  have := hw.outFloor
  have := hw.out
  have := hw.toFits.bounds.1
  have := hw.capacity
  unfold limit at this
  omega

theorem Valid.slot (hw : Valid cell W) (hi : i ≤ W.count) :
    boundary ≤ W.d+32*i ∧ W.d+32*i+32 ≤ 2^256 ∧ Away cell (W.d+32*i) 32 := by
  have hh := hw.bounds
  unfold stop at hh
  unfold Away
  omega

theorem Valid.output (hw : Valid cell W) (hi : i ≤ 160) :
    boundary ≤ W.out+i ∧ W.out+i+32 ≤ 2^256 ∧ Away cell (W.out+i) 32 := by
  have hh := hw.bounds
  have := hw.clear
  have := hw.outFloor
  unfold stop at hh
  unfold Away
  omega

theorem Valid.batch (hw : Valid cell W) : Batch.Fits cell W.d W.scratch (W.count-1) := by
  have := hw.out
  have := hw.outFloor
  have := hw.clear
  have hh := hw.capacity
  have := hw.toFits.count_pos
  unfold limit stop at hh
  exact ⟨by omega,by omega,hw.space,by omega⟩

theorem Valid.read (hw : Valid cell W) (hi : i ≤ 192) :
    boundary ≤ W.vk+i ∧ W.vk+i+32 ≤ 2^256 := by
  have := hw.vkFloor
  have := hw.vk
  have := hw.toFits.bounds
  omega

theorem site_valid {z₀ : Flow.Site}
    (hw : Weights.Fits (z₀.weights n)) : Valid (payload z₀.v z₀.bytes) (z₀.weights n) := by
  have ht := z₀.v_le
  have hz : boundary ≤ z₀.v := by
    have := z₀.start_bound
    change Flow.buf ≤ _
    omega
  refine ⟨hw,hz,?_,?_,?_⟩
  · change boundary ≤ z₀.t+160; omega
  · change boundary ≤ z₀.t+832; omega
  · change z₀.v+z₀.bytes ≤ z₀.t+832; omega

#assert_axioms Valid.bounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Valid.slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Valid.output [propext, Classical.choice, Quot.sound] native []
#assert_axioms Valid.batch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Valid.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms site_valid [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
