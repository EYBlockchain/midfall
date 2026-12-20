import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxQvmArms
import Midfall.Compiler.Coverage.SyntaxEnvelope

/-! The two token dispatchers have a common set of symbolic memory labels. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Qvm

open Midfall Midfall.Generator Midfall.Lowering
open GenAst PlanNew
open Direct (Write)
open Source (Body Toks)
open YulSemantics (Stmt Literal)
open YulSemantics.EVM

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

open Scope.Grammar (body statement expression braces)
open Backend
open Backend.Lex (Chars)

variable {c : PartialCtx} {p : QuotientProgram} {a : Replies}

open Scope (Cases)

def token0 : {f : PartialCtx → QuotientProgram → Replies → String //
    ∀ c p a, Surface.pushMemToken c p a =
      if p.opUsage.pushMemToken then f c p a else ""} := by
  refine ⟨?_,by intro c p a; delta Surface.pushMemToken; rfl⟩

def token1 : {f : PartialCtx → QuotientProgram → Replies → String //
    ∀ c p a, Surface.pushMemTokenOffset c p a =
      if p.opUsage.pushMemTokenOffset then f c p a else ""} := by
  refine ⟨?_,by intro c p a; delta Surface.pushMemTokenOffset; rfl⟩


def addrBranch (off : Bool) (n : String) : Body :=
  [yset "q_ptr" (if off then yop .add [yvar n,yvar "q_off"] else yvar n)]

def addresses (p : QuotientProgram) (off : Bool) : Cases :=
  entry p.memUsage.l0 tc.mem.l0 (addrBranch off "L_0_MPTR") ++
  entry p.memUsage.lLast tc.mem.lLast (addrBranch off "L_LAST_MPTR") ++
  entry p.memUsage.lBlind tc.mem.lBlind (addrBranch off "L_BLIND_MPTR") ++
  entry p.memUsage.beta tc.mem.beta (addrBranch off "BETA_MPTR") ++
  entry p.memUsage.gamma tc.mem.gamma (addrBranch off "GAMMA_MPTR") ++
  entry p.memUsage.x tc.mem.x (addrBranch off "X_MPTR") ++
  entry p.memUsage.theta tc.mem.theta (addrBranch off "THETA_MPTR") ++
  entry p.memUsage.trashChallenge tc.mem.trashChallenge (addrBranch off "TRASH_CHALLENGE_MPTR") ++
  entry p.memUsage.instanceEval tc.mem.instanceEval (addrBranch off "INSTANCE_EVAL_MPTR")

def selectPre : Bool → Body
  | false =>
    [ylet "q_token" (yop .byte [ylit 0, yop .mload [yvar "q_pc"]]),
      yset "q_pc" (yop .add [yvar "q_pc",ylit 1]),ylet "q_ptr" (ylit 0)]
  | true =>
    [ylet "q_word" (yop .mload [yvar "q_pc"]),
      ylet "q_token" (yop .byte [ylit 0,yvar "q_word"]),
      ylet "q_off" (yop .and [yop .shr [ylit 216,yvar "q_word"],ylit 4294967295]),
      yset "q_pc" (yop .add [yvar "q_pc",ylit 5]),ylet "q_ptr" (ylit 0)]

def selectPost (p : QuotientProgram) : Body :=
  [yif (yvar "q_has_top")
     [yif (yop .gt [yvar "q_sp", ylit p.guards.stackLast]) [yexpr (ycall "q_program_fail" [])],
      yexpr (yop .mstore [yvar "q_sp", yvar "q_top"]),
      yset "q_sp" (yop .add [yvar "q_sp", ylit 32])],
   yset "q_top" (yop .mload [yvar "q_ptr"]),
   yset "q_has_top" (ylit 1)]

def selectMem (p : QuotientProgram) (off : Bool) : Scope.S :=
  .switch (yvar "q_token") (addresses p off) (some [yexpr (ycall "q_program_fail" [])])

def headMem (k : Nat) (off : Bool) : Toks :=
  ["case",toString k,"{"] ++ body (selectPre off) ++ ["switch","q_token"]

def tailMem (p : QuotientProgram) : Toks :=
  ["default","{","q_program_fail","(",")","}"] ++ body (selectPost p) ++ ["}"]

theorem token_arm (p : QuotientProgram) (k : Nat) (off : Bool) :
    armTokens k (selectPre off ++ [selectMem p off] ++ selectPost p) =
    headMem k off ++ Scope.Grammar.cases (addresses p off) ++ tailMem p := by
  simp only [armTokens,braces,Envelope.body_append,selectMem,body,statement,
    headMem,tailMem,List.append_assoc,List.cons_append,
    List.nil_append]
  rfl

theorem token_false (c : PartialCtx) (p : QuotientProgram) :
    qArmBodyPushMemToken c p tc = selectPre false ++ [selectMem p false] ++ selectPost p := by
  rfl

theorem token_true (c : PartialCtx) (p : QuotientProgram) :
    qArmBodyPushMemTokenOffset c p tc = selectPre true ++ [selectMem p true] ++ selectPost p := by
  rfl

#assert_axioms token_arm [propext, Classical.choice, Quot.sound] native []
#assert_axioms token_false [propext, Classical.choice, Quot.sound] native []
#assert_axioms token_true [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
