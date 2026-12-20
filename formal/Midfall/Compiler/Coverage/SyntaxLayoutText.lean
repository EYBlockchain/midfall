import Midfall.Compiler.Coverage.SyntaxWholeScope
import Midfall.Compiler.Coverage.SyntaxPcsRender
import Midfall.Compiler.Coverage.SyntaxCaller

/-! Common text layout across the initial, stamped, pinned and optimized files. -/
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
variable {pv : PlanView} {q : Body} {o : Output} {repaired : Bool}

def loading (ctx : PartialCtx) (pv : PlanView) (repaired : Bool) : String :=
  if repaired then
    Direct.indent (PointCheck.lines pv) ++ "\n" ++ renderVkLoading ctx
  else renderVkLoading ctx

def weighing (ctx : PartialCtx) (o : Output) (repaired : Bool) : String :=
  if repaired then
    Weights.repairFor ctx.numInstances ctx.numNegLagranges (renderLagrange ctx) ++
      Direct.indent (guardText o) ++ "\n"
  else unbumped ctx.numInstances (renderLagrange ctx)

def assembledParts (m : Model) (pv : PlanView) (o : Output) (repaired : Bool) (qs : String) :
    VerifierParts :=
  let ctx := partialCtxOfVerifier m
  { partsOf m with
    vkLoading := loading ctx pv repaired
    lagrange := weighing ctx o repaired
    quotientAndLinearization := qs }

def standard (ctx : PartialCtx) :=
  renderQuotientAndLinearization ctx (renderQuotientHelpers ctx) (renderQuotientNumeratorBlock ctx)

/-- The main contract leaves all optional private functions inside the numerator. -/
def Private (ctx : PartialCtx) := ∀ d, ctx.quotientDirect = some d → d.functions = []

theorem space : Piece light [] := literal (by decide +kernel)

theorem line : Piece ['\n'] [] := literal (by decide +kernel)

theorem private_direct (r : RootCtx) (h : Private r.base) : verifierDirectSection r = "" := by
  rw [verifierDirectSection]
  split
  · rename_i e
    rw [h _ e]
    rfl
  · rfl

theorem local_code {u : VerifierParts} {r : RootCtx} (h : Release r.base) (p : Private r.base)
    (ht : u.traceAndGasHelpers = renderTraceAndGasHelpers r.base) :
    Piece (locals r u) (body mainLocals) := by
  rw [locals,private_direct _ p,ht,renderTraceAndGasHelpers,h.trace,h.gas]
  exact literal (by decide +kernel)

theorem carry_text (h : Load.Values ctx) :
    Lex.Segment (light ++ (renderAccumulatorHelpers ctx).toList)
      (body (helpersAt ctx.expectedHasAccumulator ctx.expectedAccOffset ctx.accMsmScratch)) := by
  cases hc : ctx.expectedHasAccumulator with
  | false => exact Carry.no_tail h.base hc
  | true =>
    obtain ⟨a,b,c⟩ := h.acc hc
    exact Carry.carried a b c

theorem load_text (h : Load.Values ctx) (hp : repaired = true → PointCheck.Shape pv) :
    Piece (loading ctx pv repaired).toList
      (body (preflight pv repaired) ++ body (Load.code ctx ctx.expectedHasAccumulator)) := by
  obtain ⟨cs,he,ht⟩ := Load.emitted h.base h.words
  have hw : Piece (renderVkLoading ctx).toList (body (Load.code ctx ctx.expectedHasAccumulator)) :=
    he.symm ▸ line.append ht
  cases repaired with
  | false => exact hw
  | true =>
    rw [loading,ite_eq_left rfl,String.toList_append]
    exact (Typing.point_lines (hp rfl)).append hw

#assert_axioms space [propext, Classical.choice, Quot.sound] native []
#assert_axioms line [propext, Classical.choice, Quot.sound] native []
#assert_axioms private_direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms local_code [propext, Classical.choice, Quot.sound] native []
#assert_axioms carry_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms load_text [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
