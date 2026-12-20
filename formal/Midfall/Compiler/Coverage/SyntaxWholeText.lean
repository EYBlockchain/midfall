import Midfall.Compiler.Coverage.SyntaxNumeratorText

/-! Compose independently checked lexical streams into one verifier from the helper prelude to the closing braces. -/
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

variable {cs : Table}

structure Core (m : Model) (pv : PlanView) : Prop where
  parser : Piece (renderTranscriptProofParser (partialCtxOfVerifier m)).toList
    (body (emitTranscriptParser pv))
  helpers : Private (partialCtxOfVerifier m)
  exponent : (partialCtxOfVerifier m).k = pv.k
  instances : (partialCtxOfVerifier m).numInstances = pv.numInstances
  negative : (partialCtxOfVerifier m).numNegLagranges = pv.numNegLagranges
  acc : (partialCtxOfVerifier m).expectedHasAccumulator = pv.hasAccumulator
  pcs : Pcs.Gives m.pcsComputations pv

theorem join_extend (xs ys zs : Chars) :
    Lex.join xs ys ++ zs = Lex.join xs (ys ++ zs) := by
  rw [Lex.join,Lex.join,List.append_assoc,List.cons_append]

theorem Core.ready (h : Core m pv) (e : Typing.Entry cs (partialCtxOfVerifier m) pv o repaired)
    (a : pv.memory.accumulatorPairingBatchMptr = 4096) (n : QuotientText pv qs q) :
    Ready m (assembledParts m pv o repaired qs)
      (verifierTail (partialCtxOfVerifier m) pv o repaired q) := by
  let r := rootCtxOfVerifier m
  let u := assembledParts m pv o repaired qs
  let ctx := partialCtxOfVerifier m
  have v := e.values
  have he := v.base
  have hl := local_code (r := r) (u := u) he h.helpers rfl
  have hload := (hl.append (load_text v e.points)).segment
  have hs : Lex.Segment (light ++ u.transcriptProofParser.toList)
      (body (emitTranscriptParser pv)) := (space.append h.parser).segment
  have hpair := Exit.emitted (u := u) he v.batch a h.acc rfl rfl
  have hh := (Helpers.helper he v.final v.scalar).segment.join (carry_text v)
  have hw := weighing_text he e.windows h.exponent h.instances h.negative e.checks
  have hc := Pcs.emitted he h.pcs
  have hj := ((((((hh.join hload).join hs).join hw).join n).join hc).join hpair)
  refine ⟨⟨rfl,rfl,rfl⟩,?_⟩
  rw [core]
  simp only [join_extend,tailTokens,verifierTail,startup,Direct.after,body_append,List.append_assoc] at hj ⊢
  exact hj

#assert_axioms join_extend [propext, Classical.choice, Quot.sound] native []
#assert_axioms Core.ready [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
