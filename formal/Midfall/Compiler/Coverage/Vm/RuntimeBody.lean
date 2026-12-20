import Midfall.Compiler.Coverage.Vm.RuntimeFront
import Midfall.Compiler.Coverage.SyntaxQvmParsed

/-! Normalized QVM release body. -/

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

open Midfall.Generator (partialCtxOfVerifier)
open Syntax.Qvm (arms native respond boundary inner finish suffix update tests)
open Midfall.Generator (QuotientSelectorTail)
set_option maxRecDepth 16384
set_option maxHeartbeats 1100000

def tail (p : QuotientProgram) (base r : Expr) (u : QuotientSelectorTail) : Scope.S :=
  yblock [ylet "q_sel_ptr" (yop .add [base,ylit u.selectorOffset]),
    yexpr (yop .mstore [yvar "q_sel_ptr",yop .mulmod [yop .mload [yvar "q_sel_ptr"],
      yop .mload [yop .add [ylit p.selectorPowerMptr,ylit u.powerOffset]],r]])]

def writeResult (p : QuotientProgram) (dst r : Expr) : Source.Body :=
  [ylet "linearization_expected_eval" (yop .addmod [ylit 0,
    yop .sub [r,yop .mload [ylit p.evalNumerMptr]],r]),
   yexpr (yop .mstore [dst,yvar "linearization_expected_eval"]),
   yexpr (yop .pop [yvar "y"])]

def tails (l : Vm.Plan) (p : QuotientProgram) :=
  if l.sortedSimple.length > 0 then
     p.selectorTailUpdates.map (tail p (ylit l.memory.selectorAccMptr) (yvar "r"))
  else []

def lastCode (l : Vm.Plan) (p : QuotientProgram) (a : Replies) : Source.Body :=
  tests p ++ a.trash.map Write.emit ++ tails l p ++ writeResult p (ylit (resultSlot l)) (yvar "r")

def staged (l : Vm.Plan) (ctx : PartialCtx) (p : QuotientProgram) (a : Replies)
    (table : Source.Table) :=
  beginVm l p ++ [running ctx p a table] ++ lastCode l p a

def body (l : Vm.Plan) (ctx : PartialCtx) (p : QuotientProgram) (a : Replies)
    (table : Source.Table) := emitQProgramFail ++ [yblock (staged l ctx p a table)]

theorem tail_closed (h : Constants l table) (us : List QuotientSelectorTail) :
    close 63 table regNames (us.map (update prog)) =
      us.map (tail prog (ylit l.memory.selectorAccMptr) (yvar "r")) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.map_cons,List.map_cons,close_cons 62]
    change tail prog (address table "SELECTOR_ACC_MPTR") (address table "r") u ::
        close 63 table regNames (us.map (update prog)) = _
    rw [address,address,h.selector,h.prime,ih]

theorem tail_names (us : List QuotientSelectorTail) :
    (us.map (update prog)).flatMap boundOf = [] := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.map_cons,List.flatMap_cons,ih]; rfl

theorem result_closed (h : Constants l table) :
    close 63 table regNames (finish prog) =
      writeResult prog (ylit (resultSlot l)) (yvar "r") := by
  change writeResult prog (address table "QUOTIENT_EVAL_MPTR") (address table "r") = _
  rw [address,address,h.result,h.prime]

theorem suffix_closed (h : Constants l table) (hc : ctx.simpleSelectorCols = l.sortedSimple) :
    close 63 table regNames (suffix ctx prog replies) = lastCode l prog replies := by
  have hb : (tests prog).flatMap boundOf = [] := rfl
  have ht : close 63 table regNames (tests prog) = tests prog := rfl
  have hw (ws : List Write) : close 63 table regNames (ws.map Write.emit) = ws.map Write.emit :=
    closed ..
  unfold suffix lastCode tails
  rw [hc]
  split
  · rw [close_append 62,close_append 62,close_append 62]
    simp only [List.flatMap_append,tail_names,no_bind,hb,List.append_nil]
    rw [ht,hw,tail_closed h,result_closed h]
  · rw [List.append_nil,close_append 62,close_append 62]
    simp only [List.flatMap_append,no_bind,hb,List.append_nil]
    rw [ht,hw,result_closed h]

theorem inner_closed (h : Constants l table) (ha : Syntax.Qvm.Active ctx prog replies)
    (hc : ctx.simpleSelectorCols = l.sortedSimple) :
    close 63 table [] (inner ctx prog replies) = staged l ctx prog replies table := by
  rw [Syntax.Qvm.inner,close_append 62,close_append 62,List.flatMap_append,prologue_names ha hc,
    prologue_closed h ha hc,List.nil_append,List.nil_append]
  change beginVm l prog ++ close 63 table regNames [Syntax.Qvm.loop ctx prog replies] ++
    close 63 table regNames (suffix ctx prog replies) = _
  rw [loop_closed,suffix_closed h hc]
  rfl

theorem substituted (h : Constants l table) (ha : Syntax.Qvm.Active ctx prog replies)
    (hc : ctx.simpleSelectorCols = l.sortedSimple) :
    inlineContractConstants table (Syntax.Qvm.program ctx prog replies) =
      body l ctx prog replies table := by
  change emitQProgramFail ++ [yblock (close 63 table [] (inner ctx prog replies))] = _
  rw [inner_closed h ha hc]
  rfl

theorem actual_body {o : CertOut}
    (h : Constants o.out.plan (constTableOf o.out.model))
    (ha : Syntax.Qvm.Certificate (partialCtxOfVerifier o.out.model) prog replies)
    (hc : o.out.model.simpleSelectorCols = o.out.plan.sortedSimple) :
    program o = body o.out.plan (partialCtxOfVerifier o.out.model) prog replies
      (constTableOf o.out.model) := by
  rw [program,Solidity.numerator,Syntax.Qvm.parsed ha.active ha.bounds ha.valid ha.pow]
  exact substituted h ha.active hc

theorem quiet_set (l : Vm.Plan) (p : QuotientProgram) :
    Pow.nonshadow (beginVm l p) = true := by
  unfold beginVm fill
  split
  · split <;> rfl
  · rfl

theorem quiet_ends (l : Vm.Plan) (p : QuotientProgram) (a : Replies) :
    Pow.nonshadow (lastCode l p a) = true := by
  have ht : Pow.nonshadow (tails l p) = true := by
    rw [tails]
    split
    · apply List.all_eq_true.mpr
      intro u hu
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
      rfl
    · rfl
  have hn := no_shadow a.trash
  simp only [lastCode,Pow.nonshadow,List.all_append] at ht hn ⊢
  rw [ht,hn]
  rfl

theorem quiet_staged (l : Vm.Plan) (ctx : PartialCtx) (p : QuotientProgram)
    (a : Replies) (table : Source.Table) :
    Pow.nonshadow (staged l ctx p a table) = true := by
  have he := quiet_ends l p a
  have hn := quiet_set l p
  simp only [staged,Pow.nonshadow,List.all_append] at he hn ⊢
  rw [he,hn]
  rfl

#assert_axioms tail_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms tail_names [propext, Classical.choice, Quot.sound] native []
#assert_axioms result_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms suffix_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms inner_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms substituted [propext, Classical.choice, Quot.sound] native []
#assert_axioms actual_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet_set [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet_ends [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet_staged [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

