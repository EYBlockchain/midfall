import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxWeave

/-! The QVM setup and interpreter registers are printed in their own lexical scope. -/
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

def init (p : QuotientProgram) : Body :=
  [ylet "y" (yop .mload [yvar "Y_MPTR"]),ylet "q_const_mptr" (ylit p.constMptr),
   ylet "q_program_mptr" (ylit p.programMptr),yexpr (yop .mstore [ylit p.evalNumerMptr,ylit 0])]

theorem start_text (a : Replies) (h : Bounds c p) :
    Span (Surface.start c p a) ("{" :: body (init p)) := by
  rewrite [Span]
  change Shifted (Text.extend (Surface.start c p a) ['\n']) _
  delta Surface.start
  simp only [Text.extend_append]
  simp only [Text.extend,Text.hex_eq,Text.literalChars]
  refine Shifted.of_piece (by kernel_rfl) ?_
  lexical_runs
  · exact h.first
  · exact h.next
  · exact h.acc

#assert_axioms start_text [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
