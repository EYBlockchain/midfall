import Midfall.Compiler.Coverage.Vm.CarryLayout

/-! The right scalar contributes exactly 160 bytes, with a bounded input frame and bounded right output frame. -/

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

theorem rightMsm (ha : Arena l cell) :
    Many (Saved cell) key fs (rhsFinal l i v)
      (msm (sites l).rightGas (yvar "acc_msm_len") (sites l).right)
      (rhsFinal l i v) 48 := by
  apply One.cons (ys := rhsFinal l i v)
  · exact One.msm ha.temp ha.right (by intros; rfl) rfl
  apply One.cons (ys := rhsFinal l i v) (One.pure (by intros; rfl))
  exact One.cons (One.pure (by intros; rfl)) (.nil (by decide))

theorem rightScalar (ha : Arena l cell) :
    Many (Saved cell) key fs (rhsReady l i v (word (scratch l))) (rightBlock (sites l))
      (rhsScalar l i v (word (scratch l) + 160)) 80 := by
  apply One.cons (ys := rhsScalar l i v (word (scratch l))) (One.pure (by intros; rfl))
  apply One.cons (ys := rhsScalar l i v (word (scratch l))) (One.pure (by intros; rfl))
  apply One.cons (ys := rhsScalar l i v (word (scratch l))) (One.pure (by intros; rfl))
  refine One.cons (One.copy ha.temp ha.right (by intros; rfl)) ?_
  refine One.cons (One.offset (v := .unknown) (j := 128) ha.temp (by decide)
    (by intros; rfl)) ?_
  exact One.cons (One.pure (by intros; rfl)) (.nil (by decide))

theorem right (hp : Book l i parent parent) (ha : Arena l cell) :
    Many (Saved cell) key ([]::parent) (lhsReady l i v .unknown)
      (Accumulator.right (sites l)) (rhsFinal l i v) 240 := by
  apply One.cons (ys := (pointers l i v).tail) (One.pure (by intros; rfl))
  apply One.cons (ys := pointers l i v) (One.pure (by intros; rfl))
  apply One.cons (ys := loadedR l i v)
  · apply One.cost (d := 194) _ (by decide)
    exact Call.init (hp.push.point_run (src := sourceR l i) hp ha.right) (by intros; rfl) rfl
  apply One.cons (ys := loadedR l i v) (One.pure (by intros; rfl))
  apply One.cons (ys := rhsReady l i v (word (scratch l))) (One.pure (by intros; rfl))
  apply One.cons (ys := rhsReady l i v (word (scratch l) + 160))
  · apply One.cost (d := 81) _ (by decide)
    exact Many.block (rightScalar ha) rfl
  apply One.cons (ys := rhsFinal l i v)
  · apply One.pure
    intro m h
    change _ = done (("acc_msm_len",Value.number 160) :: _) _
    have eq : word (scratch l) + 160 - word (scratch l) = 160 := by
      rw [BitVec.add_comm,BitVec.add_sub_cancel]
    trans done (("acc_msm_len",Value.number (word (scratch l) + 160 - word (scratch l))) ::
      rhsReady l i v (word (scratch l) + 160)) h
    · rfl
    · rw [eq]
  apply One.cons (ys := rhsFinal l i v)
  · apply One.yes (w := 160) _ (by decide) (by intros; rfl)
    apply Many.block (ys := rhsFinal l i v) _ rfl
    apply One.cons (ys := rhsFinal l i v)
    · apply One.unknown (ys := rhsFinal l i v) _ (by intros; rfl) (joinSelf _)
      apply One.cost (d := 49) _ (by decide)
      exact Many.block (rightMsm ha) rfl
    exact .nil (by decide)
  exact .nil (by decide)

#assert_axioms rightMsm [propext, Classical.choice, Quot.sound] native []
#assert_axioms rightScalar [propext, Classical.choice, Quot.sound] native []
#assert_axioms right [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
