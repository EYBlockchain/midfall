import Midfall.Compiler.Coverage.SyntaxLayoutText

/-! Exact checked weight guard and linearization text, with the original instance count. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Envelope
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Midfall.LoweringV2 (Model)
open Midfall.LoweringV3 (cAddr)
open Midfall.Generator.QuotientFold Midfall.Generator.Certified
open Flow (Origin)
open Layout (atOffset)
open PlanNew (pn)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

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

open Direct.Structured (Output guardBody guardText)
open Typing (preflight protect lag helpersAt startup verifierTail)
variable {pv : PlanView} {q : Body} {o : Output} {repaired : Bool} {qs : String}

theorem weighing_text (h : Release ctx) (hf : Patch.Fits pv.k pv.numInstances pv.numNegLagranges)
    (hk : ctx.k = pv.k) (hn : ctx.numInstances = pv.numInstances)
    (hm : ctx.numNegLagranges = pv.numNegLagranges)
    (hg : repaired = true → Print.Guards o) :
    Lex.Segment (light ++ (weighing ctx o repaired).toList)
      (body (lag repaired pv) ++ body (protect o repaired)) := by
  apply Piece.segment
  cases repaired with
  | false =>
    change Piece (light ++ (unbumped ctx.numInstances (renderLagrange ctx)).toList)
      (body (emitLagrange pv) ++ [])
    rw [List.append_nil]
    exact space.append (Patch.original h hf hk hn hm)
  | true =>
    rw [weighing,ite_eq_left rfl,String.toList_append,String.toList_append]
    have hr := ((Patch.final h hf hk hn hm).append (Print.guards (hg rfl))).append line
    rw [List.append_nil] at hr
    exact space.append hr

def Stage (ctx : PartialCtx) (q : Body) :=
  Piece (Quotient.stage ctx (renderQuotientHelpers ctx) (renderQuotientNumeratorBlock ctx)).toList
    (body q)

def QuotientText (pv : PlanView) (qs : String) (q : Body) :=
  Lex.Segment (light ++ qs.toList) (body q ++ body (emitQuotientLin pv))

theorem Stage.image (h : Stage ctx q) (hr : Release ctx) (hk : ctx.k = pv.k)
    (hu : pv.k < 2^256) : QuotientText pv (standard ctx) q := by
  rw [QuotientText,standard,Quotient.split_at hr,String.toList_append,emitQuotientLin,← hk]
  exact (space.append (h.append (Quotient.linear_text (hk.symm ▸ hu)))).segment

#assert_axioms weighing_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms Stage.image [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
