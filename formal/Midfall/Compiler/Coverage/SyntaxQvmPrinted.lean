import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxQvmSetup
import Midfall.Compiler.Coverage.SyntaxQvmEnd
import Midfall.Compiler.Coverage.SyntaxQvmDispatch

/-! The checked source reconstruction theorem for the whole arithmetic interpreter. -/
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

private theorem loop_cases (cs : Scope.Cases) :
    statement (.forLoop [] (yop .lt [yvar "q_pc",yvar "q_end"]) []
      (qvmLoopPre ++ [.switch (yvar "q_op") cs (some [yexpr (ycall "q_program_fail" [])])])) =
        before ++ Scope.Grammar.cases cs ++ afterSwitch := by
  simp only [before,afterSwitch,statement,braces,Envelope.body_append,body,
    List.append_assoc,List.append_nil,List.cons_append,List.nil_append]
  rfl

theorem loop_tokens (c : PartialCtx) (p : QuotientProgram) (a : Replies) :
    statement (loop c p a) = before ++ Scope.Grammar.cases (arms c p a) ++ afterSwitch :=
  loop_cases _

private theorem rejoin {x y z : String} {pre post : Body} {s : Scope.S} {cs : Scope.Cases}
    (l : Span x (("{" :: body pre) ++ before))
    (m : Span y (Scope.Grammar.cases cs))
    (r : Shifted z.toList (afterSwitch ++ body post ++ ["}"]))
    (eq : statement s = before ++ Scope.Grammar.cases cs ++ afterSwitch) :
    Shifted (x ++ y ++ z).toList (braces (body (pre ++ [s] ++ post))) := by
  rw [String.toList_append]
  have t := (l.append m).take r
  simpa only [braces,Envelope.body_append,body,eq,List.append_assoc,
    List.append_nil,List.nil_append,List.cons_append] using t

theorem shifted (h : Active c p a) (hb : Bounds c p) (hv : Valid a) :
    Shifted (renderQuotientNumeratorBlock c).toList (braces (body (inner c p a))) := by
  rw [Surface.joined h]
  exact rejoin (prefix_text h.calls hb) (branch_text h.unused hb hv)
    (suffix_text hb hv) (loop_tokens c p a)

theorem printed (h : Active c p a) (hb : Bounds c p) (hv : Valid a) :
    Piece (renderQuotientNumeratorBlock c).toList (braces (body (inner c p a))) :=
  (shifted h hb hv).full

#assert_axioms loop_tokens [propext, Classical.choice, Quot.sound] native []
#assert_axioms printed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
