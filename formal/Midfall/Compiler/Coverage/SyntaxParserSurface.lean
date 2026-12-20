import Midfall.Compiler.Coverage.SyntaxEnvelope
import Midfall.Compiler.Coverage.SyntaxProject
import Midfall.Compiler.Coverage.Flow.Model

/-! Specialize the existing transcript renderer to the single-phase, truncated release profile. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Parser
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Backend
open Backend.Lex (Chars)
open Source (Toks Body)
open Scope.Grammar (body)
open GenAst
set_option maxRecDepth 32768
set_option maxHeartbeats 2300000
variable {ctx : PartialCtx} {pv : PlanView} {z : Flow.Site}

structure Release (ctx : PartialCtx) (a : Nat) : Prop extends Envelope.Release ctx where
  phase : ctx.userPhases = [⟨a,0,0⟩]
  truncated : ctx.truncatedChallenges = true

private theorem single {α : Type} (x : α) (f : α → JinjaLoop → String) :
    jinjaFor [x] f = f x ⟨0,1,true,true⟩ := by
  simp [jinjaFor,List.zipIdx]

private theorem empty {α : Type} (f : α → JinjaLoop → String) :
    jinjaFor [] f = "" := rfl

def surface : {f : PartialCtx → Nat → String //
    ∀ c a, Release c a → renderTranscriptProofParser c = f c a} := by
  refine ⟨?_,by
    intro c a h
    delta renderTranscriptProofParser
    simp only [h.phase,h.truncated,h.gas,h.trace,h.defaults,single,List.range_zero,empty,
      Bool.false_eq_true,ite_true,ite_false,String.append_empty]
    rfl⟩

#assert_axioms surface [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Parser
