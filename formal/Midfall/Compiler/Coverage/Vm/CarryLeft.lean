import Midfall.Compiler.Coverage.Vm.CarryLayout

/-! The left scalar check preserves the key through scratch preparation and the conditional multiplication call. -/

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
open Accumulator (first lhs rhs scratch sites leftBlock rightBlock validation msm)
open Vm.Execution (vkBase modulus)

theorem leftMsm (ha : Arena l cell) :
    Many (Saved cell) key fs (lhsScalar l i v (.number 0))
      (msm (sites l).leftGas (ylit 160) (sites l).left)
      (lhsScalar l i v .unknown) 48 := by
  apply One.cons (ys := lhsScalar l i v (.number 0))
  · exact One.msm ha.temp ha.left (by intros; rfl) rfl
  apply One.cons (ys := lhsScalar l i v (.number 0)) (One.pure (by intros; rfl))
  exact One.cons (One.pure (by intros; rfl)) (.nil (by decide))

theorem leftScalar (ha : Arena l cell) :
    Many (Saved cell) key fs (lhsReady l i v (.number 0)) (leftBlock (sites l))
      (lhsScalar l i v .unknown) 80 := by
  apply One.cons (ys := lhsScalar l i v (.number 0)) (One.pure (by intros; rfl))
  apply One.cons (ys := lhsScalar l i v (.number 0)) (One.pure (by intros; rfl))
  apply One.cons (ys := lhsScalar l i v (.number 0)) (One.pure (by intros; rfl))
  refine One.cons (One.copy ha.temp ha.left (by intros; rfl)) ?_
  refine One.cons (One.offset (v := .unknown) (j := 128) ha.temp (by decide)
    (by intros; rfl)) ?_
  apply One.cons (ys := lhsScalar l i v .unknown)
  · apply One.unknown (ys := lhsScalar l i v .unknown) _ (by intros; rfl) lhs_merge
    apply One.cost (d := 49) _ (by decide)
    exact Many.block (leftMsm ha) rfl
  exact .nil (by decide)

theorem left (hp : Book l i parent parent) (ha : Arena l cell) :
    Many (Saved cell) key ([]::parent) (start l i v v (.number 0))
      (Accumulator.left (scratch l) (sites l)) (lhsReady l i v .unknown) 240 := by
  apply One.cons (ys := loadedL l i v v (.number 0))
  · apply One.cost (d := 194) _ (by decide)
    exact Call.init (hp.push.point_run (src := sourceL l i) hp ha.left) (by intros; rfl) rfl
  apply One.cons (ys := loadedL l i v .unknown (.number 0))
  · apply One.pure
    intro m h
    cases v <;> rfl
  apply One.cons (ys := lhsReady l i v (.number 0)) (One.pure (by intros; rfl))
  apply One.cons (ys := lhsReady l i v .unknown)
  · apply One.cost (d := 81) _ (by decide)
    exact Many.block (leftScalar ha) rfl
  exact .nil (by decide)

#assert_axioms leftMsm [propext, Classical.choice, Quot.sound] native []
#assert_axioms leftScalar [propext, Classical.choice, Quot.sound] native []
#assert_axioms left [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
