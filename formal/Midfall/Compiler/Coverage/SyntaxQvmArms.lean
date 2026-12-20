import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxSpanRuns

/-! Optional opcode arms preserve exact switch labels and argument order,
including all inserted stack, constant and selector bounds. -/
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

def tc := templateConstantsDefault.quotientVm

def entry (flag : Bool) (n : Nat) (b : Body) : Cases :=
  if flag then [(.number n,b)] else []

def armTokens (k : Nat) (b : Body) := ["case",toString k] ++ braces (body b)

theorem emit_entry {k : Nat} {s : String} {b : Body} {flag : Bool}
    (h : Span s (armTokens k b)) :
    Span (if flag then s else "") (Scope.Grammar.cases (entry flag k b)) := by
  cases flag
  · exact Span.empty
  · simpa only [entry,ite_true,Scope.Grammar.cases,List.append_nil,
      Scope.Grammar.literal,armTokens] using h

theorem cases_append (xs ys : Cases) :
    Scope.Grammar.cases (xs ++ ys) = Scope.Grammar.cases xs ++ Scope.Grammar.cases ys := by
  induction xs with
  | nil => rw [List.nil_append,Scope.Grammar.cases,List.nil_append]
  | cons h t ih =>
    obtain ⟨l,b⟩ := h
    rw [List.cons_append,Scope.Grammar.cases,ih,Scope.Grammar.cases]
    simp only [List.append_assoc]

theorem pushConst_text (a : Replies) (h : Bounds c p) :
    Span (Surface.pushConst c p a) (Scope.Grammar.cases
      (entry p.opUsage.pushConst tc.op.pushConst (qArmBodyPushConst c p tc))) := by
  delta Surface.pushConst qConstGuard qSpillGuard
  apply emit_entry
  span_runs
  · exact h.slots
  · exact h.top

theorem pushMemLiteral_text (a : Replies) (h : Bounds c p) :
    Span (Surface.pushMemLiteral c p a) (Scope.Grammar.cases
      (entry p.opUsage.pushMemLiteral tc.op.pushMemLiteral (qArmBodyPushMemLiteral c p tc))) := by
  delta Surface.pushMemLiteral qSpillGuard
  apply emit_entry
  span_runs
  · exact h.top

theorem add_text (a : Replies) (h : Bounds c p) :
    Span (Surface.add c p a) (Scope.Grammar.cases
      (entry p.opUsage.add tc.op.add (qArmBodyAdd c p tc))) := by
  delta Surface.add qPopGuard
  apply emit_entry
  span_runs
  · exact h.stack

theorem mul_text (a : Replies) (h : Bounds c p) :
    Span (Surface.mul c p a) (Scope.Grammar.cases
      (entry p.opUsage.mul tc.op.mul (qArmBodyMul c p tc))) := by
  delta Surface.mul qPopGuard
  apply emit_entry
  span_runs
  · exact h.stack

theorem neg_text (a : Replies) (c : PartialCtx) (p : QuotientProgram) :
    Span (Surface.neg c p a) (Scope.Grammar.cases
      (entry p.opUsage.neg tc.op.neg (qArmBodyNeg c p tc))) := by
  delta Surface.neg
  apply emit_entry
  span_runs

theorem main_text (a : Replies) (h : Bounds c p) :
    Span (Surface.main c p a) (Scope.Grammar.cases
      (entry p.opUsage.foldMain tc.op.foldMain (qArmBodyFoldMain c p tc))) := by
  delta Surface.main qFoldGuard
  apply emit_entry
  span_runs
  · exact h.stack
  · exact h.acc
  · exact h.acc
  · exact h.acc
  · exact h.acc

theorem selector_text (a : Replies) (h : Bounds c p) :
    Span (Surface.selector c p a) (Scope.Grammar.cases
      (entry p.opUsage.foldSelector tc.op.foldSelector (qArmBodyFoldSelector c p tc))) := by
  delta Surface.selector qFoldGuard
  apply emit_entry
  span_runs
  · exact h.count
  · have := h.max; omega
  · exact h.stack
  · exact h.acc
  · exact h.acc
  · exact h.powers

#assert_axioms emit_entry [propext, Classical.choice, Quot.sound] native []
#assert_axioms cases_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms pushConst_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms pushMemLiteral_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms add_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms mul_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms neg_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms main_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms selector_text [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
