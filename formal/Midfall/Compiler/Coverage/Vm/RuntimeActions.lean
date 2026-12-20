import Midfall.Compiler.Coverage.Vm.RuntimeFront

/-! Exact substituted arithmetic actions and successful dispatch. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Interpret

open Midfall Midfall.Halo2 Midfall.Assumptions
open YulSemantics.EVM (U256 Op)
open Vm.Execution
open Direct (num word)
open Midfall.Lowering (FrR)
open Formal (form scalar)

variable {c : Context} {s t u : Machine} {d k n p : Nat} {a b e : Expr} {x y z w : Value}
  {f : Op} {q : U256} {i : String} {vs : Locals} {xs ys : Cells}

open Direct.Structured (Bindings Output asTree covered)
open Direct (Tree Write)
variable {α β γ : Formal.Algebra} {X Y : Vm.Term} {B : Bindings} {O : Output}

open Midfall.Generator (PlannedQuotient QuotientProgram Halo2VerifyingKey)
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator (PartialCtx)
open Writes (Storage)
open Evaluator (offset spanWords stream)
variable {l : Vm.Plan} {g : PlannedQuotient} {m : Nat}

open Midfall.Lowering Midfall.Lowering.GenAst Midfall.Lowering.Inline
open Midfall.Generator.PlanNew (pn)
open Midfall.Generator (templateConstantsDefault QuotientVmTemplateConstants)
open Midfall.LoweringV2 (Model constTableOf)
open YulSemantics (Literal)
open YulSemantics.EVM (evm)
open Syntax.Qvm (Replies)
variable {table : Source.Table} {sh : List String} {ctx : PartialCtx}
  {prog : QuotientProgram} {replies : Replies} {block : Source.Body}

open Syntax.Qvm (arms native respond boundary inner finish suffix update tests)
open Midfall.Generator (QuotientSelectorTail)
set_option maxRecDepth 16384
set_option maxHeartbeats 1100000

def spill (p : QuotientProgram) : Scope.S :=
  yif (yvar "q_has_top") [
    yif (yop .gt [yvar "q_sp",ylit p.guards.stackLast]) fail,
    yexpr (yop .mstore [yvar "q_sp",yvar "q_top"]),
    yset "q_sp" (yop .add [yvar "q_sp",ylit 32])]

def loadK (p : QuotientProgram) : Source.Body :=
  [ylet "qconst" (yop .shr [ylit 240,yop .mload [yvar "q_pc"]]),
    yif (yop .gt [yvar "qconst",ylit p.guards.constMax]) fail, spill p,
    yset "q_top" (yop .mload [yop .add [yvar "q_const_mptr",yop .shl [ylit 5,yvar "qconst"]]]),
    yset "q_has_top" (ylit 1), yset "q_pc" (yop .add [yvar "q_pc",ylit 2])]

def reduceOp (p : QuotientProgram) (f : YulSemantics.EVM.Op) (r : Expr) : Source.Body :=
  [yif (yop .eq [yvar "q_sp",ylit p.stackMptr]) fail,
    yset "q_sp" (yop .sub [yvar "q_sp",ylit 32]),
    yset "q_top" (yop f [yop .mload [yvar "q_sp"],yvar "q_top",r])]

def negateOp (r : Expr) : Source.Body :=
  [yset "q_top" (yop .addmod [ylit 0,yop .sub [r,yvar "q_top"],r])]

def advanceMain (p : QuotientProgram) (r : Expr) : Source.Body :=
  [yif (yop .iszero [yop .and [yvar "q_has_top",yop .eq [yvar "q_sp",ylit p.stackMptr]]]) fail,
   ylet "q_eval" (yvar "q_top"), yset "q_has_top" (ylit 0),
   yexpr (yop .mstore [ylit p.evalNumerMptr,
     yop .mulmod [yop .mload [ylit p.evalNumerMptr],yvar "y",r]])]

def foldMain (p : QuotientProgram) (r : Expr) :=
  advanceMain p r ++ [yexpr (yop .mstore [ylit p.evalNumerMptr,
    yop .addmod [yop .mload [ylit p.evalNumerMptr],yvar "q_eval",r]])]

def selectorHeader (p : QuotientProgram) : Source.Body :=
  [ylet "q_selector_payload" (yop .shr [ylit 232,yop .mload [yvar "q_pc"]]),
    yset "q_pc" (yop .add [yvar "q_pc",ylit 3]),
    ylet "q_sel_idx" (yop .shr [ylit 16,yvar "q_selector_payload"]),
    ylet "q_sel_gap" (yop .and [yvar "q_selector_payload",ylit 65535]),
    yif (yop .iszero [yop .lt [yvar "q_sel_idx",ylit p.guards.numSelectorBuckets]]) fail,
    yif (yop .gt [yvar "q_sel_gap",ylit p.selectorMaxPower]) fail]

def scaleByGap (p : QuotientProgram) (r : Expr) : Scope.S :=
  yif (yvar "q_sel_gap") [yset "q_sel_acc" (yop .mulmod [yvar "q_sel_acc",
    yop .mload [yop .add [ylit p.selectorPowerMptr,yop .shl [ylit 5,yvar "q_sel_gap"]]], r])]

def selectorStore (p : QuotientProgram) (base r : Expr) : Source.Body :=
  [ylet "q_target_ptr" (yop .add [base,yop .shl [ylit 5,yvar "q_sel_idx"]]),
   ylet "q_sel_acc" (yop .mload [yvar "q_target_ptr"]),
   scaleByGap p r,
   yexpr (yop .mstore [yvar "q_target_ptr",yop .addmod [yvar "q_sel_acc",yvar "q_eval",r]])]

def foldAt (p : QuotientProgram) (base r : Expr) :=
  selectorHeader p ++ advanceMain p r ++ selectorStore p base r

theorem prime_address (h : Constants l table) : address table "r" = yvar "r" := by
  rw [address,h.prime]

theorem lit_closed :
    close 61 table armNames (qArmBodyPushConst ctx prog tc) = loadK prog := rfl

theorem add_closed (h : Constants l table) :
    close 61 table armNames (qArmBodyAdd ctx prog tc) = reduceOp prog .addmod (yvar "r") := by
  rw [← prime_address h]
  rfl

theorem mul_closed (h : Constants l table) :
    close 61 table armNames (qArmBodyMul ctx prog tc) = reduceOp prog .mulmod (yvar "r") := by
  rw [← prime_address h]
  rfl

theorem neg_closed (h : Constants l table) :
    close 61 table armNames (qArmBodyNeg ctx prog tc) = negateOp (yvar "r") := by
  rw [← prime_address h]
  rfl

theorem main_closed (h : Constants l table) :
    close 61 table armNames (qArmBodyFoldMain ctx prog tc) = foldMain prog (yvar "r") := by
  rw [← prime_address h]
  rfl

theorem bucket_closed (h : Constants l table) :
    close 61 table armNames (qArmBodyFoldSelector ctx prog tc) =
      foldAt prog (ylit l.memory.selectorAccMptr) (yvar "r") := by
  have hp : address table "SELECTOR_ACC_MPTR" = ylit l.memory.selectorAccMptr := by
    rw [address,h.selector]
  rw [← prime_address h,← hp]
  rfl

theorem callback_closed (ws : List Write) :
    close 61 table armNames (respond prog ws) = respond prog ws := by
  rw [respond,close_cons 60]
  refine congrArg₂ List.cons rfl ?_
  exact closed ..

theorem dispatched {ix : Nat} {label : Literal} {action : Source.Body}
    (hh : get "q_op" s.vars = some (.lit (word ix)))
    (hn : found ix (arms ctx prog replies) = some (label,block))
    (hp : close 61 table armNames block = action)
    (h : Exec c s (.stmt (.block action)) t d) (hd : 1 ≤ d := by omega) :
    Exec c s (.stmt (activeOp ctx prog replies table)) t (d+1) := by
  subst action
  have he : Eval c s (inExpr exprFuel (yvar "q_op") table armNames) (.lit (word ix)) 1 :=
    Eval.at_local hh
  rw [← max_eq_right hd]
  exact Exec.switch he hn h

#assert_axioms prime_address [propext, Classical.choice, Quot.sound] native []
#assert_axioms lit_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms add_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms mul_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms neg_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms main_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms bucket_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms callback_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms dispatched [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

