import Midfall.Compiler.Coverage.SyntaxParserWritten
import Midfall.Compiler.Coverage.SyntaxLoadProjection
import Midfall.Compiler.Coverage.SyntaxPatchText

/-! Recover all transcript surface fields from the same verifier plan used for execution. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Parser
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

omit [DecidableEq G₂] in
theorem image (ha : Accepted gi) (h : Flow.Built gi out) (g : Origin z out.out.plan cfg)
    (hn : gi.cfg.numInstances = z.n) : Image z (partialCtxOfVerifier out.out.model) := by
  have b := assembly h
  have t := Flow.taken g h hn
  refine ⟨⟨Envelope.release ha b,t.userPhases,b.truncated⟩,
    b.instances.trans hn,?_,?_,t.grouped,?_,b.layout.trans g.offsets⟩
  · rw [partialCtxOfVerifier]; exact b.lookups.trans (congrArg (·.numLookups) g.metadata)
  · rw [partialCtxOfVerifier]; exact b.sets.trans (congrArg (·.numPermutationZs) g.metadata)
  · rw [partialCtxOfVerifier]; exact b.trash.trans (congrArg (·.numTrashcans) g.metadata)

omit [DecidableEq G₂] in
theorem printed (ha : Accepted gi) (h : Flow.Built gi out) (g : Origin z out.out.plan cfg)
    (s : Small z) (hn : gi.cfg.numInstances = z.n) :
    Piece (renderTranscriptProofParser (partialCtxOfVerifier out.out.model)).toList
      (body (emitTranscriptParser (renderOf gi out).pv)) := by
  rw [(Flow.taken g h hn).raw_eq]
  exact written (image ha h g hn) (bounds s)

#assert_axioms image [propext, Classical.choice, Quot.sound] native []
#assert_axioms printed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Parser
