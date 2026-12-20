import Midfall.Compiler.PointCheck.External
import Midfall.Compiler.Fail

/-! The accumulator helpers emitted for a seven-limb point-and-scalar
layout without a fixed-base tail. The first five declarations and the
call site come directly from GenAst. The sixth binds both carried
scalars and issues one G1MSM for each successfully decoded side. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Accumulator

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop lookupFun hoist)
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul (PairingProduct)
open Direct (word number_eval)
open Source (Table Body)

abbrev Expr := YulSemantics.Expr Lowering.Op
abbrev Stmt := YulSemantics.Stmt Lowering.Op

def lhs (l : Vm.Plan) := pn l.memory.accLhsMptr
def rhs (l : Vm.Plan) := pn l.memory.accRhsMptr
def scratch (l : Vm.Plan) := l.memory.accMsmScratch
def first (l : Vm.Plan) := l.proofLayout.proofEnd + 32

structure Sites where
  input : Expr
  left : Expr
  right : Expr
  leftGas : Expr
  rightGas : Expr

def names : Sites :=
  ⟨yvar "INSTANCE_CPTR", yvar "ACC_LHS_MPTR", yvar "ACC_RHS_MPTR",
    yvar "G1MSM_GAS_1PAIR", yvar "ACC_RHS_MSM_GAS"⟩

def sites (l : Vm.Plan) : Sites :=
  ⟨ylit (first l), ylit (lhs l), ylit (rhs l), ylit 12000, ylit 12000⟩

def msm (amount len dst : Expr) : Body :=
  [ yset "out" (yop .staticcall [amount, ylit 12, yvar "acc_scratch", len, dst, ylit 128])
  , yset "out" (yop .and [yvar "out", yop .eq [yop .returndatasize [], ylit 128]])
  , yset "precompile_failed" (yop .iszero [yvar "out"]) ]

def leftBlock (a : Sites) : Body :=
  [ ylet "lhs_scalar" (yop .calldataload [yvar "lhs_scalar_ptr"])
  , yset "out" (yop .and [yvar "out", yop .lt [yvar "lhs_scalar", yvar "r"]])
  , yexpr (yop .pop [yvar "lhs_is_id"])
  , yexpr (yop .mcopy [yvar "acc_scratch", a.left, ylit 128])
  , yexpr (yop .mstore [yop .add [yvar "acc_scratch", ylit 128], yvar "lhs_scalar"])
  , yif (yvar "out") (msm a.leftGas (ylit 160) a.left) ]

def rightBlock (a : Sites) : Body :=
  [ ylet "rhs_scalar" (yop .calldataload [yvar "rhs_scalar_ptr"])
  , yset "out" (yop .and [yvar "out", yop .lt [yvar "rhs_scalar", yvar "r"]])
  , yexpr (yop .pop [yvar "rhs_is_id"])
  , yexpr (yop .mcopy [yvar "acc_pair_ptr", a.right, ylit 128])
  , yexpr (yop .mstore [yop .add [yvar "acc_pair_ptr", ylit 128], yvar "rhs_scalar"])
  , yset "acc_pair_ptr" (yop .add [yvar "acc_pair_ptr", ylit 160]) ]

def lead (offset : Nat) (a : Sites) : Body :=
  [ yset "out" (yvar "success")
  , ylet "bits" (ylit 56)
  , ylet "n" (ylit 7)
  , ylet "limb_base" (yop .shl [yvar "bits", ylit 1])
  , ylet "limbs_per_word" (ylit 4)
  , ylet "coord_words" (yop .div
      [yop .add [yvar "n", yop .sub [yvar "limbs_per_word", ylit 1]], yvar "limbs_per_word"])
  , ylet "point_words" (yop .add [yop .mul [ylit 2, yvar "coord_words"], ylit 1])
  , ylet "acc_instance_ptr" (yop .add [a.input, ylit (offset * 32)])
  , ylet "lhs_scalar_ptr" (yop .add
      [yvar "acc_instance_ptr", yop .mul [yvar "point_words", ylit 32]]) ]

def left (sp : Nat) (a : Sites) : Body :=
  [ YulSemantics.Stmt.letDecl ["lhs_ok", "lhs_is_id"] (some (ycall "load_acc_point"
      [a.left, yvar "acc_instance_ptr", yvar "bits", yvar "n", yvar "limb_base"]))
  , yset "out" (yop .and [yvar "out", yvar "lhs_ok"])
  , ylet "acc_scratch" (ylit sp)
  , yblock (leftBlock a) ]

def right (a : Sites) : Body :=
  [ ylet "rhs_instance_ptr" (yop .add [yvar "lhs_scalar_ptr", ylit 32])
  , ylet "rhs_scalar_ptr" (yop .add
      [yvar "rhs_instance_ptr", yop .mul [yvar "point_words", ylit 32]])
  , YulSemantics.Stmt.letDecl ["rhs_ok", "rhs_is_id"] (some (ycall "load_acc_point"
      [a.right, yvar "rhs_instance_ptr", yvar "bits", yvar "n", yvar "limb_base"]))
  , yset "out" (yop .and [yvar "out", yvar "rhs_ok"])
  , ylet "acc_pair_ptr" (yvar "acc_scratch")
  , yblock (rightBlock a)
  , ylet "acc_msm_len" (yop .sub [yvar "acc_pair_ptr", yvar "acc_scratch"])
  , yif (yvar "acc_msm_len")
      [yif (yvar "out") (msm a.rightGas (yvar "acc_msm_len") a.right)] ]

def validation (sp offset : Nat) (a : Sites) : Body :=
  lead offset a ++ left sp a ++ right a

def validator (sp offset : Nat) (a : Sites) : Stmt :=
  yfun "validate_public_accumulator" ["success", "r"] ["out", "precompile_failed"]
    (validation sp offset a)

def rawHelpers (l : Vm.Plan) (offset : Nat) : Body :=
  emitAccumulatorHelpers ++ [validator (scratch l) offset names]

def rawGuard : Body :=
  (emitVkLoadingArms true 0 0 0 0 0 0 0).drop 1

theorem vkLoading_tail (n k h offset limbs bits len : Nat) :
    emitVkLoadingArms true n k h offset limbs bits len =
    emitVkLoadingArms false n k h offset limbs bits len ++ rawGuard := by
  rfl

def bls : Table := [("BLS_P_HI", accFpHi), ("BLS_P_MINUS_ONE_LO", accFpMinusOneLo)]

def helpers (l : Vm.Plan) (offset : Nat) : Body :=
  Inline.inlineContractConstants bls emitAccumulatorHelpers ++
    [validator (scratch l) offset (sites l)]

def guardCode : Body :=
  [ ylet "acc_precompile_failed" (ylit 0)
  , ysetN ["success", "acc_precompile_failed"]
      (ycall "validate_public_accumulator" [yvar "success", yvar "r"])
  , yif (yop .iszero [yvar "success"])
      [ yif (yvar "acc_precompile_failed") [yexpr (ycall "fail" [ylit 0x84e81692])]
      , yexpr (ycall "fail" [ylit 0xf27905ec]) ] ]

def Layout (l : Vm.Plan) (offset : Nat) : Prop :=
  first l + (offset+12)*32 ≤ 2^256 ∧
  pn l.memory.vkMptr + l.vk.len ≤ lhs l ∧ lhs l + 128 ≤ rhs l ∧
  rhs l + 128 ≤ scratch l ∧ scratch l + 160 ≤ 2^256

instance (l : Vm.Plan) (offset : Nat) : Decidable (Layout l offset) := by
  unfold Layout
  infer_instance

def check (l : Vm.Plan) (offset : Nat) (cs : Table) : Bool :=
  decide (Layout l offset) &&
    YulSemantics.SyntaxEq.stmtsBeq (Inline.inlineContractConstants cs (rawHelpers l offset)) (helpers l offset) &&
    YulSemantics.SyntaxEq.stmtsBeq (Inline.inlineContractConstants cs rawGuard) guardCode

structure Checked (l : Vm.Plan) (offset : Nat) (cs : Table) : Prop where
  layout : Layout l offset
  functions : Inline.inlineContractConstants cs (rawHelpers l offset) = helpers l offset
  body : Inline.inlineContractConstants cs rawGuard = guardCode

theorem checked {l : Vm.Plan} {offset : Nat} {cs : Table} (h : check l offset cs = true) :
    Checked l offset cs := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, YulSemantics.SyntaxEq.stmtsBeq_eq _ _ h.1.2, YulSemantics.SyntaxEq.stmtsBeq_eq _ _ h.2⟩

#assert_axioms vkLoading_tail [propext, Classical.choice, Quot.sound] native []
#assert_axioms checked [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

