import Midfall.Compiler.Coverage.Vm.CarryCalls
import Midfall.Compiler.Coverage.Vm.CarryLoop

/-! The seven-limb packing and coordinate loops have concrete trip counts and access only calldata. -/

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

variable {P : Heap → Prop}

theorem Book.shift_run (hb : Book l i fs parent) :
    Call P key fs "load_acc_coord_shifted" (params src) [.unknown,.unknown] 64 := by
  apply Call.resolved (ys := (shiftVars src 7).drop 2) hb.shift _ rfl
  apply Many.block (ys := (shiftVars src 7).tail) _ rfl
  apply One.cons (ys := (shiftVars src 0).tail) (One.pure (by intros; rfl))
  exact One.cons (shift_loop (by decide)) (.nil (by decide))

theorem Book.packing_run (hb : Book l i fs parent) :
    Call P key fs "check_acc_coord_packing"
      [.number src,.number 56,.number 7,.number 4] [.unknown] 64 := by
  apply Call.resolved (ys := (packVars src 2).drop 2) hb.packing _ rfl
  apply Many.block (ys := (packVars src 2).tail) _ rfl
  apply One.cons (ys := (packVars src 0).drop 2) (One.pure (by intros; rfl))
  apply One.cons (ys := (packVars src 0).tail) (One.pure (by intros; rfl))
  exact One.cons (pack_loop (by decide)) (.nil (by decide))

theorem Book.sentinel_run (hb : Book l i fs parent) :
    Call P key fs "is_bls_p_minus_one" [.unknown,.unknown] [.unknown] 64 := by
  apply Call.pure
  intro n hn h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [applyFun,hb.sentinel]
  rfl

#assert_axioms Book.shift_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Book.packing_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Book.sentinel_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
