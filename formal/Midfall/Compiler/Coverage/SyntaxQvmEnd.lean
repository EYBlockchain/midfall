import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxQvmCallbacks

/-! Trailing checks, post-VM family, selector updates and the final accumulator write. -/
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

def afterSwitch : Toks := ["default","{","q_program_fail","(",")","}","}"]

theorem after_text (a : Replies) (h : Bounds c p) :
    Span (Surface.after c p a) (afterSwitch ++ body (tests p)) := by
  delta Surface.after
  span_runs
  exact h.stack

def selectorTails : {q : String × (QuotientProgram → QuotientSelectorTail → String) //
    ∀ c p a, Surface.tail c p a =
      if c.simpleSelectorCols.length > 0 then
        q.1 ++ jinjaFor p.selectorTailUpdates (fun u _ => q.2 p u) else ""} := by
  refine ⟨⟨?_,?_⟩,by intro c p a; delta Surface.tail; rfl⟩

theorem tail_heading : Span selectorTails.val.1 [] := by
  simp only [selectorTails]
  span_runs

theorem tail_text (a : Replies) (h : Bounds c p) :
    Span (Surface.tail c p a) (body
      (if c.simpleSelectorCols.length > 0 then p.selectorTailUpdates.map (update p) else [])) := by
  rw [selectorTails.property]
  split
  · refine tail_heading.append (Span.lines _ (selectorTails.val.2 p) (update p) ?_)
    intro u hu
    simp only [selectorTails]
    span_runs
    · exact (h.tails u hu).1
    · exact h.powers
    · exact (h.tails u hu).2
  · exact Span.empty

theorem result_text (a : Replies) (h : Bounds c p) :
    Shifted (Surface.result c p a).toList (body (finish p) ++ ["}"]) := by
  rw [Text.extend_empty]
  delta Surface.result
  simp only [Text.extend_append]
  simp only [Text.extend,Text.hex_eq,Text.literalChars]
  refine Shifted.of_piece (by kernel_rfl) ?_
  lexical_runs
  exact h.acc

theorem suffix_text (h : Bounds c p) (v : Valid a) :
    Shifted (Surface.suffixText c p a).toList (afterSwitch ++ body (suffix c p a) ++ ["}"]) := by
  rw [Surface.suffixText,String.toList_append]
  have t := (((after_text a h).append (trash_text c p v)).append
    (tail_text a h)).take (result_text a h)
  simpa only [suffix,Envelope.body_append,List.append_assoc] using t

#assert_axioms selectorTails [propext, Classical.choice, Quot.sound] native []
#assert_axioms after_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms tail_heading [propext, Classical.choice, Quot.sound] native []
#assert_axioms tail_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms result_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms suffix_text [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
