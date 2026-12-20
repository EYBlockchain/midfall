import Midfall.Compiler.Coverage.Vm.CarryPointWrites

/-! The checked point helper preserves its caller and verifier key across both identity and non-identity paths. -/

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

theorem Book.nonId (hp : Book l i parent parent) (hf : Frame (Saved cell) p 128) :
    Many (Saved cell) key ([]::[]::parent) (flags p src) nonIdArm (decoded p src) 160 := by
  have ha := hp.push.push
  apply One.cons (ys := xVals p src)
  · apply One.cost (d := 130) _ (by decide)
    exact Call.init (ha.coord_run (src := src) hp) (by intros; rfl) rfl
  apply One.cons (ys := yVals p src)
  · apply One.cost (d := 130) _ (by decide)
    exact Call.init (ha.coord_run (src := src+64) hp) (by intros; rfl) rfl
  apply One.cons (ys := yVals p src) (One.pure (by intros; rfl))
  apply One.cons (ys := decoded p src) (One.pure (by intros; rfl))
  apply One.cons (ys := decoded p src) (One.pure (by intros; rfl))
  exact (pointData hf).cost (by decide)

def pointArgs (p : Nat) (src : U256) : Values :=
  [.number (word p),.number src,.number 56,.number 7,.number (word (2 ^ 56))]

theorem Book.point_run (hb : Book l i fs parent) (hp : Book l i parent parent)
    (hf : Frame (Saved cell) p 128) :
    Call (Saved cell) key fs "load_acc_point" (pointArgs p src) [.unknown,.unknown] 192 := by
  apply Call.resolved (ys := pointBase p src .unknown .unknown) hb.point _ rfl
  apply Many.block (ys := flags p src) _ rfl
  apply One.cons (ys := (pointVars p src (.number 0) (.number 0)).drop 2)
    (One.pure (by intros; rfl))
  apply One.cons (ys := (pointVars p src (.number 0) (.number 0)).tail)
    (One.pure (by intros; rfl))
  apply One.cons (ys := pointVars p src (.number 0) (.number 0)) (One.pure (by intros; rfl))
  apply One.cons (ys := pointVars p src .unknown (.number 0)) (One.pure (by intros; rfl))
  apply One.cons (ys := flags p src) (One.pure (by intros; rfl))
  apply One.cons (ys := flags p src)
  · apply One.unknown (ys := flags p src) _ (by intros; rfl) (joinSelf _)
    apply One.cost (d := 33) _ (by decide)
    exact Many.block (pointZero hf) rfl
  apply One.cons (ys := flags p src)
  · apply One.unknown (ys := flags p src) _ (by intros; rfl) (joinSelf _)
    apply One.cost (d := 161) _ (by decide)
    exact Many.block (hp.nonId hf) rfl
  exact .nil (by decide)

#assert_axioms Book.nonId [propext, Classical.choice, Quot.sound] native []
#assert_axioms Book.point_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
