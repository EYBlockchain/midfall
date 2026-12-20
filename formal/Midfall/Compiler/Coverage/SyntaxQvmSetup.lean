import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxQvmStart
import Midfall.Compiler.Coverage.SyntaxSpanRuns
import Midfall.Compiler.Coverage.SyntaxEnvelope
import Midfall.Compiler.Backend.Replace
import Midfall.Compiler.Backend.Split

/-! Selector initialization, register setup and the optional opcode legend. -/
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

def clear (n : Nat) : Scope.S :=
  yfor [ylet "q_sel_zero_off" (ylit 0)]
    (yop .lt [yvar "q_sel_zero_off",ylit (n*32)])
    [yset "q_sel_zero_off" (yop .add [yvar "q_sel_zero_off",ylit 32])]
    [yexpr (yop .mstore [yop .add [yvar "SELECTOR_ACC_MPTR",yvar "q_sel_zero_off"],ylit 0])]

def tabulate (k pow : Nat) : Scope.S :=
  yblock [ylet "q_y_power" (ylit 1),
    yfor [ylet "q_y_power_i" (ylit 1)] (yop .lt [yvar "q_y_power_i",ylit (k+1)])
      [yset "q_y_power_i" (yop .add [yvar "q_y_power_i",ylit 1])]
      [yset "q_y_power" (yop .mulmod [yvar "q_y_power",yvar "y",yvar "r"]),
       yexpr (yop .mstore [yop .add [ylit pow,yop .shl [ylit 5,yvar "q_y_power_i"]],
         yvar "q_y_power"])]]

def selectorSetup (c : PartialCtx) (p : QuotientProgram) : Body :=
  let n := c.simpleSelectorCols.length
  if n > 0 then
    [clear n] ++ (if p.selectorMaxPower > 0 then
      [tabulate p.selectorMaxPower p.selectorPowerMptr] else [])
  else []

def registers (p : QuotientProgram) : Body :=
  [ylet "q_pc" (yvar "q_program_mptr"),
   ylet "q_end" (yop .add [yvar "q_program_mptr",ylit p.len]),
   ylet "q_sp" (ylit p.stackMptr),ylet "q_top" (ylit 0),ylet "q_has_top" (ylit 0)]

private theorem split_empty (s : String) : "".splitOn s = [""] := by
  rw [Text.split]
  simp only [String.toList_empty,Text.splitChars]
  split <;> rfl

private theorem subst_empty (s t : String) (hs : s ≠ "") : "".replace s t = "" := by
  apply String.toList_inj.mp
  rw [Text.replace _ _ _ hs, String.toList_empty]
  rfl

theorem empty_inline : qGenNested [] = [] := by
  have e : yulTokens "" = [] := by
    simp (disch := decide) only [yulTokens,splitWs,flattenWs,padYulPunct,stripYulComments,stripLineComment,
      split_empty,List.map_cons,List.map_nil,String.intercalate_singleton,List.foldl_cons,
      List.foldl_nil,subst_empty]
    rfl
  unfold qGenNested qGenFlat
  change (match YulParse.parseLines [] with | some b => b | none => []) = []
  rw [YulParse.parseLines,String.intercalate_nil,e]
  kernel_rfl

theorem prologue (h : Match c a) :
    qvmPrologue c p templateConstantsDefault.quotientVm =
      init p ++ selectorSetup c p ++ registers p := by
  rw [qvmPrologue,h.inlines,empty_inline,List.append_nil]
  rfl

theorem setup_text (a : Replies) (h : Bounds c p) :
    Span (Surface.zeroing c p a) (body (selectorSetup c p)) := by
  delta Surface.zeroing
  simp only [selectorSetup]
  by_cases hs : c.simpleSelectorCols.length > 0
  · by_cases hp : p.selectorMaxPower > 0
    · simp only [hs,hp,ite_true]
      span_runs
      · exact h.selector
      · exact h.max
      · exact h.powers
    · simp only [hs,hp,ite_true,ite_false,String.append_empty]
      span_runs
      exact h.selector
  · simp only [hs,ite_false,body]
    exact Span.empty

theorem registers_text (a : Replies) (h : Bounds c p) :
    Span (Surface.registers c p a) (body (registers p)) := by
  delta Surface.registers
  span_runs
  · exact h.len
  · exact h.stack

theorem legend (c : PartialCtx) (p : QuotientProgram) (a : Replies) :
    Span (Surface.legend c p a) [] := by
  delta Surface.legend
  repeat' apply Span.blank
  all_goals apply Span.conditional
  all_goals span_runs

def before := ["for","{","}","lt","(","q_pc",",","q_end",")","{","}","{"] ++
  body qvmLoopPre ++ ["switch","q_op"]

theorem before_text (c : PartialCtx) (p : QuotientProgram) (a : Replies) :
    Span (Surface.before c p a) before := by
  delta Surface.before
  span_runs

theorem prefix_text (h : Match c a) (w : Bounds c p) : Span (Surface.prefixText c p a)
    (("{" :: body (qvmPrologue c p templateConstantsDefault.quotientVm)) ++ before) := by
  have res := ((((start_text a w).append (setup_text a w)).append
    (registers_text a w)).append (legend c p a)).append (before_text c p a)
  rw [prologue h,Envelope.body_append,Envelope.body_append]
  simpa only [Surface.prefixText,List.cons_append,List.append_nil] using res

#assert_axioms empty_inline [propext, Classical.choice, Quot.sound] native []
#assert_axioms prologue [propext, Classical.choice, Quot.sound] native []
#assert_axioms setup_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms registers_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms legend [propext, Classical.choice, Quot.sound] native []
#assert_axioms before_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms prefix_text [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
