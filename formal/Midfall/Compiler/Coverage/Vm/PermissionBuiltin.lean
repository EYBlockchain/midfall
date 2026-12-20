import Midfall.Compiler.Coverage.Vm.PermissionOperators
import Midfall.Compiler.Coverage.Vm.PermissionMemory

/-! The symbolic builtin signatures bound argument depth and simulate checked operations. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage.Permission

open Midfall Midfall.Yul
open YulSemantics.EVM
open Permissions
open Syntax.Access (Saved Away Finishes Same Runs payload next_done)
open Midfall.CheckedGenerator.Vm

variable {key : Option (List UInt8)} {fs : Funs} {base xs ys : Vars} {h k : Heap}
  {cell : Cell} {ctx : Execution.Context} {σ τ μ : Execution.Machine}
  {vs : Values} {v u : Value} {a b c : Execution.Value} {w : U256}
  {ls ms : Execution.Locals} {x : String} {e : Execution.Expr}
  {n m p fuel : Nat} {body : Execution.Block} {ws : Execution.Cells}
  {op : Execution.Opcode} {as : List Execution.Value} {es : List Execution.Expr}

theorem builtin_length (hb : Execution.builtin ctx.fields ctx.fixed ws op as = some a) :
    as.length ≤ 3 := by
  match as with
  | [] | [_] | [_,_] | [_,_,_] => simp
  | _::_::_::_::_ => contradiction

theorem builtin (r : Ready key cell ctx) (hs : Saved cell h) (g : Guard cell ws)
    (ht : Match as vs) (hb : Execution.builtin ctx.fields ctx.fixed ws op as = some a) :
    ∃ z, operate key boundary h op vs = done [z] h ∧ Holds a z := by
  cases ht with
  | nil => contradiction
  | cons hv t =>
    cases t with
    | nil => exact unary r hs g hv hb
    | cons hu t =>
      cases t with
      | nil => exact binary hv hu hb
      | cons hw t =>
        cases t with
        | nil => exact ternary hb
        | cons => contradiction

#assert_axioms builtin_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms builtin [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission
