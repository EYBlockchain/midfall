import Midfall.Compiler.Weights.Ops

/-! Closed syntax and stack states of the generated batch helper.
A kernel reduction ties all 34 statements to the upstream generator.
The fast path is unreachable for the checked Lagrange window. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun restore)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst (yop yvar ylit yexpr ylet yset ysetN yif yfor ycall)
open Direct (word num heap number_eval)
open Opening (store Frame)
open Source (Body)

namespace Batch

open Midfall.LoweringV3.BatchInvert (helperBody biSingleArm)
open Midfall.Lowering.GenAst (emitBatchInvertAt modexpFrameStores)

def reject : Body := [yset "ret" (ylit 0), .leave]

def beginBody (single : Body) : Body :=
  [ yset "ret" (yvar "success")
  , yif (yop .iszero [yvar "ret"]) [.leave]
  , yif (yop .lt [yvar "mptr_end", yvar "mptr_start"]) reject
  , ylet "count_bytes" (yop .sub [yvar "mptr_end", yvar "mptr_start"])
  , yif (yop .iszero [yvar "count_bytes"]) [.leave]
  , yif (yop .eq [yvar "count_bytes", ylit 32]) single
  , ylet "gp_mptr" (yvar "scratch_mptr")
  , ylet "gp" (yop .mload [yvar "mptr_start"])
  , yif (yop .iszero [yop .lt [yvar "gp", yvar "r"]]) reject
  , ylet "mptr" (yop .add [yvar "mptr_start", ylit 32]) ]

def forwardTest := yop .lt [yvar "mptr", yop .sub [yvar "mptr_end", ylit 32]]
def forwardBody : Body :=
  [ ylet "x" (yop .mload [yvar "mptr"])
  , yif (yop .iszero [yop .lt [yvar "x", yvar "r"]]) reject
  , yset "gp" (yop .mulmod [yvar "gp", yvar "x", yvar "r"])
  , yexpr (yop .mstore [yvar "gp_mptr", yvar "gp"])
  , yset "mptr" (yop .add [yvar "mptr", ylit 32])
  , yset "gp_mptr" (yop .add [yvar "gp_mptr", ylit 32]) ]

def forward := yfor [] forwardTest [] forwardBody

def bridgeBody : Body :=
  [ ylet "x_last" (yop .mload [yvar "mptr"])
  , yif (yop .iszero [yop .lt [yvar "x_last", yvar "r"]]) reject
  , yset "gp" (yop .mulmod [yvar "gp", yvar "x_last", yvar "r"])
  , yif (yop .iszero [yvar "gp"]) reject ]

def stores := modexpFrameStores "gp_mptr" (yvar "gp") (yvar "r") templateConstantsDefault

def invertBody (amount : Expr) : Body :=
  [ yset "ret" (yop .staticcall [amount, ylit 5, yvar "gp_mptr", ylit 192,
        yvar "gp_mptr", ylit 32])
  , yset "ret" (yop .and
        [yvar "ret", yop .eq [yop .returndatasize [], ylit 32]])
  , yset "precompile_failed" (yop .iszero [yvar "ret"])
  , yif (yop .iszero [yvar "ret"]) [.leave]
  , ylet "all_inv" (yop .mload [yvar "gp_mptr"])
  , ylet "first_mptr" (yvar "mptr_start")
  , ylet "second_mptr" (yop .add [yvar "first_mptr", ylit 32])
  , yset "gp_mptr" (yop .sub [yvar "gp_mptr", ylit 32]) ]

def backwardTest := yop .lt [yvar "second_mptr", yvar "mptr"]
def backwardBody : Body :=
  [ ylet "inv" (yop .mulmod [yvar "all_inv", yop .mload [yvar "gp_mptr"], yvar "r"])
  , yset "all_inv" (yop .mulmod [yvar "all_inv", yop .mload [yvar "mptr"], yvar "r"])
  , yexpr (yop .mstore [yvar "mptr", yvar "inv"])
  , yset "mptr" (yop .sub [yvar "mptr", ylit 32])
  , yset "gp_mptr" (yop .sub [yvar "gp_mptr", ylit 32]) ]

def backward := yfor [] backwardTest [] backwardBody

def endBody : Body :=
  [ ylet "inv_first" (yop .mulmod [yvar "all_inv", yop .mload [yvar "second_mptr"], yvar "r"])
  , ylet "inv_second" (yop .mulmod [yvar "all_inv", yop .mload [yvar "first_mptr"], yvar "r"])
  , yexpr (yop .mstore [yvar "first_mptr", yvar "inv_first"])
  , yexpr (yop .mstore [yvar "second_mptr", yvar "inv_second"]) ]

def body (single : Body) (amount : Expr) :=
  beginBody single ++ [forward] ++ bridgeBody ++ stores ++ invertBody amount ++ [backward] ++ endBody

def gasExpr (cs : Inline.Consts) : Expr :=
  match cs.lookup "MODEXP_GAS" with
  | some n => ylit n
  | none => yvar "MODEXP_GAS"

theorem emitted (cs : Inline.Consts) :
    helperBody cs emitBatchInvertAt = body (biSingleArm cs) (gasExpr cs) := by kernel_rfl

variable {c : ExternalCalls} {g : ExternalGas} {f : FunEnv (Dialect c g)}

def decl (single : Body) (gasN : Nat) : FDecl (Dialect c g) :=
  ⟨["success","mptr_start","mptr_end","scratch_mptr","r"], ["ret","precompile_failed"],
    body single (ylit gasN)⟩

def HasBatch (f : FunEnv (Dialect c g)) : Prop :=
  ∃ parent single gasN, lookupFun f "batch_invert" = some (decl single gasN, parent)

theorem HasBatch.push (h : HasBatch f) : HasBatch ([]::f) := by
  obtain ⟨p,w,n,hp⟩ := h
  exact ⟨p,w,n,hp⟩

theorem hasBatch_of_generated {cs : Inline.Consts} {n : Nat} {parent : FunEnv (Dialect c g)}
    (hlookup : lookupFun f "batch_invert" = some
      (⟨["success","mptr_start","mptr_end","scratch_mptr","r"], ["ret","precompile_failed"],
        helperBody cs emitBatchInvertAt⟩, parent))
    (hgas : cs.lookup "MODEXP_GAS" = some n) : HasBatch f := by
  rw [emitted, gasExpr, hgas] at hlookup
  exact ⟨parent, biSingleArm cs, n, hlookup⟩

abbrev Vars := List (String × U256)

def entry (a e b : Nat) (ret : U256) : Vars :=
  [("success",1),("mptr_start",word a),("mptr_end",word e),("scratch_mptr",word b),
   ("r",word r),("ret",ret),("precompile_failed",0)]

def going (a e b p q : Nat) (acc : FrR) : Vars :=
  [("mptr",word p),("gp",frWord acc),("gp_mptr",word q),
   ("count_bytes",word (e-a))] ++ entry a e b 1

def middle (a e b p q : Nat) (last total : FrR) : Vars :=
  ("x_last",frWord last)::going a e b p q total

def back (a e b p q : Nat) (last total inv : FrR) : Vars :=
  [("second_mptr",word (a+32)),("first_mptr",word a),("all_inv",frWord inv)] ++
    middle a e b p q last total

#assert_axioms emitted [propext] native []
#assert_axioms hasBatch_of_generated [propext, Quot.sound] native []

end Batch

end Midfall.CheckedGenerator.Weights

