import Midfall.Compiler.PointCheck.Layout
import YulSemantics.PrettyPrint

/-!
A compact preflight block for raw proof points. The prefix loop and two
singletons use a one-pair staticcall with a literal gas allowance and zero
scalar. The first 160 bytes of VK memory are temporary until the key copy.
A leading size test excludes EVM zero-padding of missing proof bytes.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.PointCheck

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.Yul (PairingProduct bytesAppend g1Of? g1PointMsmValid g1MsmPairs? g1MsmValidInput
  g1MsmOutput g1MsmRelation)
open Midfall.LoweringV2 (callsOf)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)

def cursor : String := "raw_g1_cursor"

def reject : Block := [.exprStmt (.builtin .revert [num 0, num 0])]

def copy (dst : Nat) (src : Expr) : Stmt :=
  .exprStmt (.builtin .calldatacopy [num dst, src, num 128])

def zero (dst : Nat) : Stmt :=
  .exprStmt (.builtin .mstore [num (dst+128), num 0])

def call (dst : Nat) : Expr :=
  .builtin .staticcall [
    num Yul.g1MsmOnePairGasScheduled, num 0x0c, num dst, num 160, num 0, num 0]

def test (dst : Nat) : Stmt :=
  .cond (.builtin .iszero [call dst]) reject

def point (dst : Nat) (src : Expr) : Block := [copy dst src, zero dst, test dst]

def init (first : Nat) : Block := [.letDecl [cursor] (some (num first))]

def cond (last : Nat) : Expr := .builtin .lt [.var cursor, num last]

def post : Block := [.assign [cursor] (.builtin .add [.var cursor, num 128])]

def loop (dst first last : Nat) : Stmt :=
  .forLoop (init first) (cond last) post (point dst (.var cursor))

def longEnough (n : Nat) : Stmt :=
  .cond (.builtin .lt [.builtin .calldatasize [], num n]) reject

def inner (pv : PlanView) : Block :=
  let dst := scratch pv
  [longEnough (limit pv), loop dst (start pv) (stop pv)] ++
    point dst (num (fPos pv)) ++ point dst (num (piPos pv))

def body (pv : PlanView) : Block := [.block (inner pv)]

def lines (pv : PlanView) : List String :=
  (YulSemantics.EVM.printStmt (.block (inner pv))).splitOn "\n"

theorem closed (cs : Inline.Consts) (pv : PlanView) :
    Inline.inlineContractConstants cs (body pv) = body pv := by
  rfl

theorem hoist (pv : PlanView) (c : ExternalCalls) (g : ExternalGas) :
    YulSemantics.hoist (Dialect c g) (body pv) = [] := rfl

#assert_axioms closed [propext] native []
#assert_axioms hoist [propext, Quot.sound] native []

end Midfall.CheckedGenerator.PointCheck
