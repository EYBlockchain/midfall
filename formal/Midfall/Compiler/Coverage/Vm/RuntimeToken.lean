import Midfall.Compiler.Coverage.Vm.RuntimeActions

/-! Concrete token and displacement dispatch in the two relative load instructions. -/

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

open Midfall.Generator (qMemTheta qMemInstanceEval)

def tokenNames := armNames ++ ["q_token","q_pc","q_ptr"]
def offsetNames := armNames ++ ["q_word","q_token","q_off","q_pc","q_ptr"]

def atOffset (base : Expr) := yop .add [base,yvar "q_off"]

def choices (p : QuotientProgram) (f : Expr → Expr) : Cases :=
  (if p.memUsage.l0 then [(.number tc.mem.l0,[yset "q_ptr" (f (yvar "L_0_MPTR"))])] else []) ++
  (if p.memUsage.lLast then [(.number tc.mem.lLast,[yset "q_ptr" (f (yvar "L_LAST_MPTR"))])] else []) ++
  (if p.memUsage.lBlind then [(.number tc.mem.lBlind,[yset "q_ptr" (f (yvar "L_BLIND_MPTR"))])] else []) ++
  (if p.memUsage.beta then [(.number tc.mem.beta,[yset "q_ptr" (f (yvar "BETA_MPTR"))])] else []) ++
  (if p.memUsage.gamma then [(.number tc.mem.gamma,[yset "q_ptr" (f (yvar "GAMMA_MPTR"))])] else []) ++
  (if p.memUsage.x then [(.number tc.mem.x,[yset "q_ptr" (f (yvar "X_MPTR"))])] else []) ++
  (if p.memUsage.theta then [(.number tc.mem.theta,[yset "q_ptr" (f (yvar "THETA_MPTR"))])] else []) ++
  (if p.memUsage.trashChallenge then [(.number tc.mem.trashChallenge,[yset "q_ptr" (f (yvar "TRASH_CHALLENGE_MPTR"))])] else []) ++
  (if p.memUsage.instanceEval then [(.number tc.mem.instanceEval,[yset "q_ptr" (f (yvar "INSTANCE_EVAL_MPTR"))])] else [])

theorem chosen (f : Expr → Expr) (i : Nat) (p : QuotientProgram) :
    found i (choices p f) =
      (((((((((optional i tc.mem.l0 p.memUsage.l0 [yset "q_ptr" (f (yvar "L_0_MPTR"))]).or
      (optional i tc.mem.lLast p.memUsage.lLast [yset "q_ptr" (f (yvar "L_LAST_MPTR"))])).or
      (optional i tc.mem.lBlind p.memUsage.lBlind [yset "q_ptr" (f (yvar "L_BLIND_MPTR"))])).or
      (optional i tc.mem.beta p.memUsage.beta [yset "q_ptr" (f (yvar "BETA_MPTR"))])).or
      (optional i tc.mem.gamma p.memUsage.gamma [yset "q_ptr" (f (yvar "GAMMA_MPTR"))])).or
      (optional i tc.mem.x p.memUsage.x [yset "q_ptr" (f (yvar "X_MPTR"))])).or
      (optional i tc.mem.theta p.memUsage.theta [yset "q_ptr" (f (yvar "THETA_MPTR"))])).or
      (optional i tc.mem.trashChallenge p.memUsage.trashChallenge [yset "q_ptr" (f (yvar "TRASH_CHALLENGE_MPTR"))])).or
      (optional i tc.mem.instanceEval p.memUsage.instanceEval [yset "q_ptr" (f (yvar "INSTANCE_EVAL_MPTR"))])) := by
  exact (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (found_optional i tc.mem.l0 [yset "q_ptr" (f (yvar "L_0_MPTR"))] p.memUsage.l0)
      (found_optional i tc.mem.lLast [yset "q_ptr" (f (yvar "L_LAST_MPTR"))] p.memUsage.lLast))
      (found_optional i tc.mem.lBlind [yset "q_ptr" (f (yvar "L_BLIND_MPTR"))] p.memUsage.lBlind))
      (found_optional i tc.mem.beta [yset "q_ptr" (f (yvar "BETA_MPTR"))] p.memUsage.beta))
      (found_optional i tc.mem.gamma [yset "q_ptr" (f (yvar "GAMMA_MPTR"))] p.memUsage.gamma))
      (found_optional i tc.mem.x [yset "q_ptr" (f (yvar "X_MPTR"))] p.memUsage.x))
      (found_optional i tc.mem.theta [yset "q_ptr" (f (yvar "THETA_MPTR"))] p.memUsage.theta))
      (found_optional i tc.mem.trashChallenge [yset "q_ptr" (f (yvar "TRASH_CHALLENGE_MPTR"))] p.memUsage.trashChallenge))
      (found_optional i tc.mem.instanceEval [yset "q_ptr" (f (yvar "INSTANCE_EVAL_MPTR"))] p.memUsage.instanceEval))

theorem choose_public (h : prog.memUsage.instanceEval = true) :
    found qMemInstanceEval (choices prog id) = some
      (.number qMemInstanceEval,[yset "q_ptr" (yvar "INSTANCE_EVAL_MPTR")]) := by
  rw [chosen,h]
  rfl

theorem choose_theta (h : prog.memUsage.theta = true) :
    found qMemTheta (choices prog atOffset) = some
      (.number qMemTheta,[yset "q_ptr" (atOffset (yvar "THETA_MPTR"))]) := by
  rw [chosen,h]
  rfl

def readToken : Source.Body :=
  [ylet "q_token" (yop .byte [ylit 0,yop .mload [yvar "q_pc"]]),
   yset "q_pc" (yop .add [yvar "q_pc",ylit 1]), ylet "q_ptr" (ylit 0)]

def readOffset : Source.Body :=
  [ylet "q_word" (yop .mload [yvar "q_pc"]),
   ylet "q_token" (yop .byte [ylit 0,yvar "q_word"]),
   ylet "q_off" (yop .and [yop .shr [ylit 216,yvar "q_word"],ylit 4294967295]),
   yset "q_pc" (yop .add [yvar "q_pc",ylit 5]), ylet "q_ptr" (ylit 0)]

def tokenSwitch (p : QuotientProgram) (table : Source.Table) (ns : List String) (f : Expr → Expr) :=
  closeOne 60 table ns (.switch (yvar "q_token") (choices p f) (some fail))

def readPtr (p : QuotientProgram) : Source.Body :=
  [spill p, yset "q_top" (yop .mload [yvar "q_ptr"]),yset "q_has_top" (ylit 1)]

theorem token_closed :
    close 61 table armNames (qArmBodyPushMemToken ctx prog tc) =
      readToken ++ [tokenSwitch prog table tokenNames id] ++ readPtr prog := rfl

theorem offset_closed :
    close 61 table armNames (qArmBodyPushMemTokenOffset ctx prog tc) =
      readOffset ++ [tokenSwitch prog table offsetNames atOffset] ++ readPtr prog := rfl

theorem public_switch (h : Constants l table) (he : prog.memUsage.instanceEval = true)
    (hr : get "q_token" s.vars = some (.lit (word qMemInstanceEval)))
    (hu : update "q_ptr" (.lit (word (pn l.memory.instanceEvalMptr))) s.vars = some vs)
    (hl : vs.length = s.vars.length) :
    Exec c s (.stmt (tokenSwitch prog table tokenNames id)) ⟨vs,s.writes⟩ 5 := by
  have hq : Eval c s (inExpr exprFuel (yvar "q_token") table tokenNames)
      (.lit (word qMemInstanceEval)) 1 := Eval.at_local hr
  refine Exec.switch (bad := fail) (n := 60) (k := 4) hq (choose_public he) ?_
  change Exec c s (.stmt (.block [yset "q_ptr" (address table "INSTANCE_EVAL_MPTR")])) _ 4
  rw [address,h.publicInput]
  exact Exec.same (Exec.single (Exec.assign (Eval.literal _) hu)) rfl hl

theorem theta_switch (h : Constants l table) (he : prog.memUsage.theta = true)
    (hr : get "q_token" s.vars = some (.lit (word qMemTheta)))
    (ho : get "q_off" s.vars = some (.lit (word p)))
    (hu : update "q_ptr" (.lit (word (pn l.memory.thetaMptr) + word p)) s.vars = some vs)
    (hl : vs.length = s.vars.length) :
    Exec c s (.stmt (tokenSwitch prog table offsetNames atOffset)) ⟨vs,s.writes⟩ 6 := by
  have hq : Eval c s (inExpr exprFuel (yvar "q_token") table offsetNames)
      (.lit (word qMemTheta)) 1 := Eval.at_local hr
  refine Exec.switch (bad := fail) (n := 60) (k := 5) hq (choose_theta he) ?_
  change Exec c s (.stmt (.block [yset "q_ptr" (atOffset (address table "THETA_MPTR"))])) _ 5
  rw [address,h.theta]
  exact Exec.same (Exec.single (Exec.assign
    (Eval.concrete .add (Eval.literal _) (Eval.at_local ho)) hu)) rfl hl

#assert_axioms chosen [propext, Classical.choice, Quot.sound] native []
#assert_axioms choose_public [propext, Classical.choice, Quot.sound] native []
#assert_axioms choose_theta [propext, Classical.choice, Quot.sound] native []
#assert_axioms token_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms offset_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms public_switch [propext, Classical.choice, Quot.sound] native []
#assert_axioms theta_switch [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

