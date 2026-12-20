import Midfall.Compiler.Coverage.Vm.CarryDigits
import Midfall.Compiler.Coverage.Vm.CarryBranch

/-! Verify the coordinate decoder, including both branches of the field sentinel conversion. -/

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

def coordVars (src : U256) (v : Value) : Vars :=
  [("src",.number src),("bits",.number 56),("n",.number 7),
   ("base",.number (word (2 ^ 56))),("limbs_per_word",.number 4),
   ("ok",.unknown),("hi",v),("lo",v)]

def coordEnd (src : U256) (v : Value) : Vars :=
  ("was_p_minus_one",.unknown) :: coordVars src v

theorem coord_join :
    joinVars (coordEnd src .unknown) (coordEnd src (.number 0)) = some (coordEnd src .unknown) := by
  unfold coordEnd coordVars
  repeat apply joinCons
  rfl

theorem Book.coord_run (hb : Book l i fs parent) (hp : Book l i parent parent) :
    Call (Saved cell) key fs "load_acc_coord" (params src)
      [.unknown,.unknown,.unknown] 128 := by
  have ha := hp.push
  apply Call.resolved (ys := coordVars src .unknown) hb.coord _ rfl
  apply Many.block (ys := coordEnd src .unknown) _ rfl
  apply One.cons (ys := coordVars src (.number 0))
  · apply One.cost (d := 66) _ (by decide)
    exact Call.assign (ha.packing_run (src := src)) (by intros; rfl) rfl
  apply One.cons (ys := coordVars src .unknown)
  · apply One.cost (d := 66) _ (by decide)
    exact Call.assign (ha.shift_run (src := src)) (by intros; rfl) rfl
  apply One.cons (ys := coordVars src .unknown) (One.pure (by intros; rfl))
  apply One.cons (ys := coordEnd src .unknown)
  · apply One.cost (d := 66) _ (by decide)
    exact Call.init ha.sentinel_run (by intros; rfl) rfl
  apply One.cons (ys := coordEnd src .unknown)
  · exact One.unknown (ys := coordEnd src (.number 0)) (One.pure (by intros; rfl))
      (by intros; rfl) coord_join
  apply One.cons (ys := coordEnd src .unknown)
  · exact One.unknown (ys := coordEnd src .unknown) (One.pure (by intros; rfl))
      (by intros; rfl) (joinSelf _)
  exact One.cons (One.pure (by intros; rfl)) (.nil (by decide))

#assert_axioms coord_join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Book.coord_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
