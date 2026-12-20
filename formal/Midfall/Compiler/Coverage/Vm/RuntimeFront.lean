import Midfall.Compiler.Coverage.Vm.RuntimeArms
import Midfall.Compiler.Coverage.SyntaxQvmSurface
import Midfall.Compiler.Coverage.SyntaxQvmSetup

/-! Exact contraction of the QVM prologue, register window and dispatch into its scoped constant-substituted form. -/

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

def baseNames : List String := ["y","q_const_mptr","q_program_mptr"]

def regNames : List String := baseNames ++ ["q_pc","q_end","q_sp","q_top","q_has_top"]

def armNames : List String := regNames ++ ["q_op","q_pc"]

def address (table : Source.Table) (x : String) : Expr :=
  match table.lookup x with
  | some p => ylit p
  | none => yvar x

def prepare (p : QuotientProgram) (y : Expr) : Source.Body :=
  [ylet "y" (yop .mload [y]), ylet "q_const_mptr" (ylit p.constMptr),
   ylet "q_program_mptr" (ylit p.programMptr),
   yexpr (yop .mstore [ylit p.evalNumerMptr,ylit 0])]

def clearBuckets (n : Nat) (base : Expr) : Scope.S :=
  yfor [ylet "q_sel_zero_off" (ylit 0)]
    (yop .lt [yvar "q_sel_zero_off",ylit (n*32)])
    [yset "q_sel_zero_off" (yop .add [yvar "q_sel_zero_off",ylit 32])]
    [yexpr (yop .mstore [yop .add [base,yvar "q_sel_zero_off"],ylit 0])]

def makePowers (p : QuotientProgram) (r : Expr) : Scope.S :=
  yblock [ylet "q_y_power" (ylit 1),
    yfor [ylet "q_y_power_i" (ylit 1)]
      (yop .lt [yvar "q_y_power_i",ylit (p.selectorMaxPower+1)])
      [yset "q_y_power_i" (yop .add [yvar "q_y_power_i",ylit 1])]
      [yset "q_y_power" (yop .mulmod [yvar "q_y_power",yvar "y",r]),
       yexpr (yop .mstore [yop .add [ylit p.selectorPowerMptr,yop .shl [ylit 5,yvar "q_y_power_i"]],
         yvar "q_y_power"])]]

def fill (n : Nat) (p : QuotientProgram) (base r : Expr) : Source.Body :=
  if n > 0 then [clearBuckets n base] ++
    (if p.selectorMaxPower > 0 then [makePowers p r] else []) else []

def registers (p : QuotientProgram) : Source.Body :=
  [ylet "q_pc" (yvar "q_program_mptr"),
   ylet "q_end" (yop .add [yvar "q_program_mptr",ylit p.len]),
   ylet "q_sp" (ylit p.stackMptr), ylet "q_top" (ylit 0), ylet "q_has_top" (ylit 0)]

def beginVm (l : Vm.Plan) (p : QuotientProgram) :=
  prepare p (ylit (ySlot l)) ++ fill l.sortedSimple.length p
    (ylit l.memory.selectorAccMptr) (yvar "r") ++ registers p

theorem prepare_closed :
    close 63 table [] (prepare prog (yvar "Y_MPTR")) =
      prepare prog (address table "Y_MPTR") := rfl

theorem fill_closed :
    close 63 table baseNames (fill n prog (yvar "SELECTOR_ACC_MPTR") (yvar "r")) =
      fill n prog (address table "SELECTOR_ACC_MPTR") (address table "r") := by
  rw [fill,fill]
  split
  · split <;> rfl
  · rfl

theorem fill_no_let : (fill n prog a e).flatMap boundOf = [] := by
  rw [fill]
  split
  · split <;> rfl
  · rfl

theorem prologue (ha : Syntax.Qvm.Active ctx prog replies)
    (hc : ctx.simpleSelectorCols = l.sortedSimple) :
    qvmPrologue ctx prog tc = prepare prog (yvar "Y_MPTR") ++
      fill l.sortedSimple.length prog (yvar "SELECTOR_ACC_MPTR") (yvar "r") ++ registers prog := by
  rw [qvmPrologue,ha.calls.inlines,hc]
  rw [Syntax.Qvm.empty_inline,List.append_nil]
  rfl

theorem prologue_closed (h : Constants l table) (ha : Syntax.Qvm.Active ctx prog replies)
    (hc : ctx.simpleSelectorCols = l.sortedSimple) :
    close 63 table [] (qvmPrologue ctx prog tc) = beginVm l prog := by
  rw [prologue ha hc,close_append 62,close_append 62,prepare_closed,List.flatMap_append,
    fill_no_let,List.append_nil]
  change prepare prog (address table "Y_MPTR") ++
    close 63 table baseNames _ ++ registers prog = _
  rw [fill_closed,address,address,address,h.y,h.selector,h.prime]
  rfl

theorem prologue_names (ha : Syntax.Qvm.Active ctx prog replies)
    (hc : ctx.simpleSelectorCols = l.sortedSimple) :
    (qvmPrologue ctx prog tc).flatMap boundOf = regNames := by
  rw [prologue ha hc,List.flatMap_append,List.flatMap_append,fill_no_let,List.append_nil]
  rfl

def fail : Source.Body := [yexpr (ycall "q_program_fail" [])]

def activeOp (ctx : PartialCtx) (p : QuotientProgram) (a : Replies) (table : Source.Table) :
    Scope.S := closeOne 61 table armNames (Syntax.Qvm.dispatch ctx p a)

def driver (ctx : PartialCtx) (p : QuotientProgram) (a : Replies) (table : Source.Table) :
    Source.Body := qvmLoopPre ++ [activeOp ctx p a table]

def progress := yop .lt [yvar "q_pc",yvar "q_end"]

def running (ctx : PartialCtx) (p : QuotientProgram) (a : Replies) (table : Source.Table) :
    Scope.S := yfor [] progress [] (driver ctx p a table)

theorem loop_closed :
    close 63 table regNames [Syntax.Qvm.loop ctx prog replies] = [running ctx prog replies table] :=
  rfl

#assert_axioms prepare_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms fill_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms fill_no_let [propext, Classical.choice, Quot.sound] native []
#assert_axioms prologue [propext, Classical.choice, Quot.sound] native []
#assert_axioms prologue_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms prologue_names [propext, Classical.choice, Quot.sound] native []
#assert_axioms loop_closed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

