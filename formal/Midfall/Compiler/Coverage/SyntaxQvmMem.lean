import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxQvmTokens

/-! Textual recovery of the pushMemToken arm, including the dynamic token switch. -/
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


namespace Token0

def firstPart := template_run% token0 [0,3]
def lastPart := template_run% token0 [12,15]

theorem header (c : PartialCtx) (p : QuotientProgram) (a : Replies) :
    Span (firstPart c p a) (headMem tc.op.pushMemToken false) := by
  delta firstPart
  span_runs

theorem footer (a : Replies) (h : Bounds c p) :
    Span (lastPart c p a) (tailMem p) := by
  delta lastPart qSpillGuard
  span_runs
  exact h.top

theorem slot0 (c : PartialCtx) (p : QuotientProgram) (a : Replies) :
    Span ((template_run% token0 [3,4]) c p a) (Scope.Grammar.cases
      (entry p.memUsage.l0 tc.mem.l0 (addrBranch false "L_0_MPTR"))) := by
  apply emit_entry
  span_runs

theorem slot1 (c : PartialCtx) (p : QuotientProgram) (a : Replies) :
    Span ((template_run% token0 [4,5]) c p a) (Scope.Grammar.cases
      (entry p.memUsage.lLast tc.mem.lLast (addrBranch false "L_LAST_MPTR"))) := by
  apply emit_entry
  span_runs

theorem slot2 (c : PartialCtx) (p : QuotientProgram) (a : Replies) :
    Span ((template_run% token0 [5,6]) c p a) (Scope.Grammar.cases
      (entry p.memUsage.lBlind tc.mem.lBlind (addrBranch false "L_BLIND_MPTR"))) := by
  apply emit_entry
  span_runs

theorem slot3 (c : PartialCtx) (p : QuotientProgram) (a : Replies) :
    Span ((template_run% token0 [6,7]) c p a) (Scope.Grammar.cases
      (entry p.memUsage.beta tc.mem.beta (addrBranch false "BETA_MPTR"))) := by
  apply emit_entry
  span_runs

theorem slot4 (c : PartialCtx) (p : QuotientProgram) (a : Replies) :
    Span ((template_run% token0 [7,8]) c p a) (Scope.Grammar.cases
      (entry p.memUsage.gamma tc.mem.gamma (addrBranch false "GAMMA_MPTR"))) := by
  apply emit_entry
  span_runs

theorem slot5 (c : PartialCtx) (p : QuotientProgram) (a : Replies) :
    Span ((template_run% token0 [8,9]) c p a) (Scope.Grammar.cases
      (entry p.memUsage.x tc.mem.x (addrBranch false "X_MPTR"))) := by
  apply emit_entry
  span_runs

theorem slot6 (c : PartialCtx) (p : QuotientProgram) (a : Replies) :
    Span ((template_run% token0 [9,10]) c p a) (Scope.Grammar.cases
      (entry p.memUsage.theta tc.mem.theta (addrBranch false "THETA_MPTR"))) := by
  apply emit_entry
  span_runs

theorem slot7 (c : PartialCtx) (p : QuotientProgram) (a : Replies) :
    Span ((template_run% token0 [10,11]) c p a) (Scope.Grammar.cases
      (entry p.memUsage.trashChallenge tc.mem.trashChallenge (addrBranch false "TRASH_CHALLENGE_MPTR"))) := by
  apply emit_entry
  span_runs

theorem slot8 (c : PartialCtx) (p : QuotientProgram) (a : Replies) :
    Span ((template_run% token0 [11,12]) c p a) (Scope.Grammar.cases
      (entry p.memUsage.instanceEval tc.mem.instanceEval (addrBranch false "INSTANCE_EVAL_MPTR"))) := by
  apply emit_entry
  span_runs

theorem collect (a : Replies) (h : Bounds c p) :
    Span (token0.val c p a)
      (armTokens tc.op.pushMemToken (qArmBodyPushMemToken c p tc)) := by
  rw [token_false, token_arm]
  simp only [addresses,cases_append,← List.append_assoc]
  have e := ((((((((((header c p a).append (slot0 c p a)).append (slot1 c p a)).append (slot2 c p a)).append (slot3 c p a)).append (slot4 c p a)).append (slot5 c p a)).append (slot6 c p a)).append (slot7 c p a)).append (slot8 c p a)).append
    (footer a h)
  unfold lastPart at e
  simp only [← String.append_assoc] at e
  exact e

end Token0

theorem pushMemToken_text (a : Replies) (h : Bounds c p) :
    Span (Surface.pushMemToken c p a) (Scope.Grammar.cases
      (entry p.opUsage.pushMemToken tc.op.pushMemToken (qArmBodyPushMemToken c p tc))) := by
  rw [token0.property]
  exact emit_entry (Token0.collect a h)

#assert_axioms pushMemToken_text [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
