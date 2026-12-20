import Midfall.Compiler.Coverage.Vm.CarrySteps

/-! Conservative execution of unknown accumulator branches retains the copied key on both paths. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace Midfall.CheckedGenerator.Coverage.Permission.Carry

open Midfall Midfall.Yul
open Source (Body)
open Scope (S E)
open YulSemantics.EVM
open YulSemantics (lookupFun hoist)
open Permissions
open Syntax.Access
open Direct (word num)
open Accumulator (shiftDecl sentinelDecl packingDecl coordDecl pointDecl validateDecl)
open Midfall.Lowering.GenAst (yvar yop ylit ycall ylet yset yexpr yif yblock)
variable {key : Option (List UInt8)} {fs parent : Funs} {whole b : Body}
  {l : Vm.Plan} {i d p q n m : Nat} {xs ys : Vars} {vs : Values} {h k : Heap}
  {v u : Value} {src : U256} {cell : Cell} {s : S} {e : E}
  {x : String} {post : Vars → Heap → Prop}
  {ns : List String} {es : List E} {ws : Values} {zs : Vars}
  {P : Heap → Prop} {α : Type}

theorem joinCons (hj : joinVars xs ys = some zs) (x : String) (v : Value) :
    joinVars ((x,v)::xs) ((x,v)::ys) = some ((x,v)::zs) := by
  simp [joinVars,hj]

theorem joinSelf (xs : Vars) : joinVars xs xs = some xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨x,v⟩ := p
    exact joinCons ih x v

theorem joinDone (hj : joinVars xs ys = some zs) :
    join (done xs h) (done ys k) = done zs (meet h k) := by
  simp [join,done,merge,hj,joinReturns]

theorem One.unknown (hb : One (Saved cell) key fs xs (.block b) ys d)
    (he : ∀ m h, (engine key boundary (m+d)).expr fs xs h e = done [.unknown] h)
    (hj : joinVars xs ys = some zs) :
    One (Saved cell) key fs xs (.cond e b) zs (d+1) := by
  intro n hn h hh
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k,hk,hsk⟩ := hb (m+d) (by omega) hh
  refine ⟨_,?_,hh.meet hsk⟩
  change (engine key boundary (m+d+1)).stmt _ _ _ _ = _
  rw [stage_succ]
  simp only [stage,evalStmt,he,next_done,onTrue,Permissions.test,hk,joinDone hj]

theorem One.yes (hb : One P key fs xs (.block b) ys d)
    {w : U256} (hw : w ≠ 0)
    (he : ∀ m h, (engine key boundary (m+d)).expr fs xs h e = done [.number w] h) :
    One P key fs xs (.cond e b) ys (d+1) := by
  intro n hn h hh
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k,hk,hsk⟩ := hb (m+d) (by omega) hh
  refine ⟨_,?_,hsk⟩
  change (engine key boundary (m+d+1)).stmt _ _ _ _ = _
  rw [stage_succ]
  simp only [stage,evalStmt,he,next_done,onTrue,Permissions.test,decide_eq_true hw,hk]

#assert_axioms joinCons [propext, Classical.choice, Quot.sound] native []
#assert_axioms joinSelf [propext, Classical.choice, Quot.sound] native []
#assert_axioms joinDone [propext, Classical.choice, Quot.sound] native []
#assert_axioms One.unknown [propext, Classical.choice, Quot.sound] native []
#assert_axioms One.yes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
