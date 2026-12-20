import Midfall.Compiler.Coverage.SyntaxEnvelope
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxProject
import Midfall.Compiler.Coverage.SyntaxQvmSplit

/-! Factor the release template before the common quotient linearization. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Quotient
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Midfall.LoweringV2 (Model)
open Midfall.LoweringV3 (cAddr)
open Midfall.Generator.QuotientFold Midfall.Generator.Certified
open Flow (Origin)
open Layout (atOffset)
open PlanNew (pn)

set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}


open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2
open Solidity (Artifact)
open Decider

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂] {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {ar : Artifact}

open Source (Body Table Verifier)
open Direct (num)
open YulSemantics.EVM
open Backend
variable {ctx : PartialCtx} {p : Shell.Pin} {m : Model}

open Backend.Lex (Chars)
open Source (Toks)
open Scope.Grammar (body braces)


open Envelope (light)
open GenAst

open Evaluator (Ports ports callerRaw)
variable {ext : QuotientExternal} {pin : Evaluator.Pin} {s t : String}


def surface : {f : PartialCtx → String → String → String //
    ∀ ctx s t, Envelope.Release ctx → renderQuotientAndLinearization ctx s t = f ctx s t} := by
  refine ⟨?_,by
    intro ctx s t h
    delta renderQuotientAndLinearization
    simp only [h.trace,h.gas,h.probe,Bool.false_eq_true,ite_false,String.append_empty]
    rfl⟩

def stage := template_run% surface [0,1]
def linear := template_run% surface [1,4]

theorem split_at (h : Envelope.Release ctx) :
    renderQuotientAndLinearization ctx s t = stage ctx s t ++ linear ctx s t := by
  rw [surface.property ctx s t h]
  unfold stage linear
  simp only [surface,String.append_assoc]

theorem inline (h : ctx.quotientExternal = none) (d : ctx.quotientDirect = none) :
    stage ctx s t = s ++ t := by
  simp only [stage,h,d]

theorem direct {d : DirectQuotientRendering} (h : ctx.quotientExternal = none) (hd : ctx.quotientDirect = some d) :
    stage ctx s t = jinjaFor d.block (fun line _ => "\n            " ++ line) := by
  simp only [stage,h,hd]

def remote : {f : QuotientExternal → Nat → String //
    ∀ ctx s t pin ext, ctx.quotientExternal = some ext →
    ctx.expectedQuotientCodehash = some pin →
    stage ctx s t = f ext ctx.simpleSelectorCols.length} := by
  refine ⟨?_,by
    intro ctx s t pin ext hv hp
    simp only [stage,hv,hp]
    generalize ctx.simpleSelectorCols.length = n
    rfl⟩

theorem linear_text (h : ctx.k < 2^256) :
    Piece (linear ctx s t).toList (body (emitQuotientLinAt ctx.k)) := by
  rw [Text.extend_empty]
  delta linear
  simp only [Text.extend_append]
  simp only [Text.extend,Text.decimal_chars,Text.literalChars]
  lexical_runs
  exact h
#assert_axioms split_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms linear_text [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Quotient
