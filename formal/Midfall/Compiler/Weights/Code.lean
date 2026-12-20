import Midfall.Compiler.Weights.Source
import Midfall.Compiler.Weights.Ops
import Midfall.Compiler.Weights.Image

/-! Literal Lagrange program used by the execution proof. The checker
compares it against the actual closed, parsed Solidity fragment. The
only extra guard skips inversion on domain points. -/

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

open Midfall.Generator.PlanNew (pn)

structure Config where
  k : Nat
  n : Nat
  m : Nat
  vk : Nat
  x : Nat
  scratch : Nat
  d : Nat
  out : Nat
  instanceBase : Nat
  deriving Repr

def config (l : Vm.Plan) (pv : PlanView) : Config :=
  let m := l.memory
  ⟨pv.k, pv.numInstances, pv.numNegLagranges, pn m.vkMptr, pn m.xMptr,
    m.batchInvertScratchMptr, m.lagrangeDenomsMptr, pn m.xNMptr, pv.proofLayout.proofEnd+32⟩

namespace Config

def omega (w : Config) := w.vk + 128
def first (w : Config) := w.vk + 192
def weight (w : Config) := w.vk + 96
def count (w : Config) := nodeCount w.n w.m
def stop (w : Config) := w.d + 32*w.count
def zero (w : Config) := w.d + 32*w.m
/-- This pointer stops at L₀ when the input is empty. -/
def publicStop (w : Config) := w.zero + 32*w.n
def limit (w : Config) := w.stop + 32

def squareTest := yop .lt [yvar "idx",yvar "k"]
def squarePost : Body := [yset "idx" (yop .add [yvar "idx",ylit 1])]
def squareBody : Body := [yset "x_n" (yop .mulmod [yvar "x_n",yvar "x_n",yvar "r"])]
def square := yfor [ylet "idx" (ylit 0)] squareTest squarePost squareBody

def start (w : Config) : Body :=
  [ ylet "k" (ylit w.k)
  , ylet "x" (yop .mload [ylit w.x])
  , ylet "x_n" (yvar "x")
  , square
  , ylet "omega" (yop .mload [ylit w.omega])
  , ylet "mptr" (ylit w.d)
  , ylet "mptr_end" (yop .add [yvar "mptr",ylit (w.count*32)]) ]

def sweepInit (w : Config) : Body := [ylet "pow_of_omega" (yop .mload [ylit w.first])]
def sweepTest := yop .lt [yvar "mptr",yvar "mptr_end"]
def sweepPost : Body := [yset "mptr" (yop .add [yvar "mptr",ylit 32])]
def sweepBody (e : Expr) : Body :=
  [ yexpr (yop .mstore [yvar "mptr",e])
  , yset "pow_of_omega" (yop .mulmod [yvar "pow_of_omega",yvar "omega",yvar "r"]) ]

def denomExpr := yop .addmod [yvar "x",yop .sub [yvar "r", yvar "pow_of_omega"],yvar "r"]
def weightExpr := yop .mulmod [yvar "l_i_common",
  yop .mulmod [yop .mload [yvar "mptr"],yvar "pow_of_omega",yvar "r"],yvar "r"]
def sweep (w : Config) (e : Expr) := yfor w.sweepInit sweepTest sweepPost (sweepBody e)

def batchArgs (w : Config) :=
  [yvar "success", ylit w.d, yop .add [yvar "mptr_end",ylit 32], ylit w.scratch, yvar "r"]

def conditional (w : Config) : Stmt :=
  yif (yvar "x_n_minus_1") [ysetN ["success","lagrange_precompile_failed"]
    (ycall "batch_invert" w.batchArgs)]

def invert (w : Config) : Body :=
  [ ylet "x_n_minus_1" (yop .addmod [yvar "x_n",yop .sub [yvar "r",ylit 1],yvar "r"])
  , yexpr (yop .mstore [yvar "mptr_end",yvar "x_n_minus_1"])
  , w.conditional
  , yset "mptr" (ylit w.d)
  , ylet "l_i_common" (yop .mulmod [yvar "x_n_minus_1",yop .mload [ylit w.weight],yvar "r"]) ]

def blindInit (w : Config) : Body :=
  [ylet "l_i_cptr_end" (yop .add [ylit w.d,ylit (w.m*32)])]
def blindTest := yop .lt [yvar "l_i_cptr",yvar "l_i_cptr_end"]
def blindPost : Body := [yset "l_i_cptr" (yop .add [yvar "l_i_cptr",ylit 32])]
def blindBody : Body := [yset "l_blind"
  (yop .addmod [yvar "l_blind",yop .mload [yvar "l_i_cptr"],yvar "r"])]
def blind (w : Config) : Body :=
  [ ylet "l_blind" (yop .mload [yop .add [ylit w.d,ylit 32]])
  , ylet "l_i_cptr" (yop .add [ylit w.d,ylit 64])
  , yfor w.blindInit blindTest blindPost blindBody ]

def instanceInit (w : Config) : Body :=
  [ ylet "instance_cptr" (ylit w.instanceBase)
  , ylet "instance_cptr_end" (yop .add [yvar "instance_cptr",ylit (w.n*32)]) ]
def instanceTest := yop .lt [yvar "instance_cptr",yvar "instance_cptr_end"]
def instancePost : Body :=
  [ yset "instance_cptr" (yop .add [yvar "instance_cptr",ylit 32])
  , yset "l_i_cptr" (yop .add [yvar "l_i_cptr",ylit 32]) ]
def instanceBody : Body := [yset "instance_eval" (yop .addmod [yvar "instance_eval",
  yop .mulmod [yop .mload [yvar "l_i_cptr"],yop .calldataload [yvar "instance_cptr"],yvar "r"],
  yvar "r"])]
def evaluateInstance (w : Config) : Body :=
  [ ylet "instance_eval" (ylit 0)
  , yfor w.instanceInit instanceTest instancePost instanceBody ]

def save (w : Config) : Body :=
  [ ylet "x_n_minus_1_inv" (yop .mload [yvar "mptr_end"])
  , ylet "l_last" (yop .mload [ylit w.d])
  , ylet "l_0" (yop .mload [yop .add [ylit w.d,ylit (w.m*32)]])
  , yexpr (yop .mstore [ylit w.out,yvar "x_n"])
  , yexpr (yop .mstore [ylit (w.out+32),yvar "x_n_minus_1_inv"])
  , yexpr (yop .mstore [ylit (w.out+64),yvar "l_last"])
  , yexpr (yop .mstore [ylit (w.out+96),yvar "l_blind"])
  , yexpr (yop .mstore [ylit (w.out+128),yvar "l_0"])
  , yexpr (yop .mstore [ylit (w.out+160),yvar "instance_eval"]) ]

def body (w : Config) : Body := w.start ++ [w.sweep denomExpr] ++ w.invert ++ [w.sweep weightExpr]
  ++ w.blind ++ w.evaluateInstance ++ w.save

def failure (cs : Source.Table) : Body :=
  [ yif (yvar "lagrange_precompile_failed") [yexpr (ycall "fail"
      [ylit ((cs.lookup "ERR_PRECOMPILE_FAILED").getD 0)])]
  , yexpr (ycall "fail" [ylit ((cs.lookup "ERR_PROOF_REJECTED").getD 0)]) ]

def code (w : Config) (cs : Source.Table) : Body :=
  [ ylet "lagrange_precompile_failed" (ylit 0), .block w.body
  , yif (yop .iszero [yvar "success"]) (failure cs) ]

theorem hoist_empty (w : Config) (c : ExternalCalls) (g : ExternalGas) :
    hoist (Dialect c g) w.body = [] := by kernel_rfl

end Config

#assert_axioms Config.hoist_empty [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

