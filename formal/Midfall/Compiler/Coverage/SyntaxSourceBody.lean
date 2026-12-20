import Midfall.Compiler.Coverage.SyntaxFileChecks
import Midfall.Compiler.Decider.Inspect

/-! Relate the parsed verifier tail to the two exact target decompositions. -/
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

open Typing (Supply common carried Numerator)
open Solidity (viewOf)
open YulSemantics (Stmt)
variable {cs : Table}

open Solidity (Bundle)
variable {B : Bundle} {v : Variant} {d : Direct.Build} {b : Body}

def prologue (ctx : PartialCtx) :=
  Helpers.code ctx.scalarInvScratchMptr ++
    helpersAt ctx.expectedHasAccumulator ctx.expectedAccOffset ctx.accMsmScratch

theorem plain (m : Model) (pv : PlanView) (o : Output) (q : Body) :
    let ctx := partialCtxOfVerifier m
    mainGuardBlock ++ verifierTail ctx pv o false q =
    mainGuardBlock ++ prologue ctx ++ mainLocals ++ Load.code ctx ctx.expectedHasAccumulator ++
      emitTranscriptParser pv ++ emitLagrange pv ++ q ++ Direct.after pv := by
  simp only [verifierTail,prologue,preflight,protect,startup,lag,Bool.false_eq_true,ite_false,
    List.nil_append,List.append_assoc]

theorem release_body (m : Model) (pv : PlanView) (o : Output) (q : Body) :
    let ctx := partialCtxOfVerifier m
    mainGuardBlock ++ verifierTail ctx pv o true q =
    mainGuardBlock ++ prologue ctx ++ mainLocals ++ PointCheck.body pv ++
      Load.code ctx ctx.expectedHasAccumulator ++ emitTranscriptParser pv ++ Weights.emit pv ++
      guardBody o ++ q ++ emitQuotientLin pv ++ Solidity.remainder pv := by
  simp only [verifierTail,prologue,preflight,protect,startup,lag,ite_true,Direct.after,
    Solidity.remainder,List.append_assoc]

namespace FilePlan
variable (h : FilePlan gi ar z cfg)
include h
omit [DecidableEq G₂]

theorem helpers :
    Helpers.code (partialCtxOfVerifier ar.output.out.model).scalarInvScratchMptr =
      emitHelpers (viewOf gi ar) := by
  have hv : ar.output.out.plan.memory.finalPairingScratchMptr = 4672 := by
    rw [← Assembly.memory h.published.model]
    exact h.values.final
  rw [emitHelpers,emitScalarInvAt,emitEcPairingAt,pairingScratchOf]
  change Helpers.code ar.output.out.model.memory.scalarInvScratchMptr =
    emitFail ++ emitScalarInv ar.output.out.plan.memory.scalarInvScratchMptr templateConstantsDefault ++
      emitTranscriptHelpers ++ emitBatchInvertAt ++
      emitEcPairing ar.output.out.plan.memory.finalPairingScratchMptr _ _ _
  rw [Assembly.memory h.published.model,hv]
  rfl

theorem prologue_eq :
    prologue (partialCtxOfVerifier ar.output.out.model) = rawFunctions (renderOf gi ar.output) := by
  rw [prologue,h.helpers,rawFunctions]
  apply congrArg (List.append (emitHelpers (viewOf gi ar)))
  simp only [partialCtxOfVerifier,Assembly.memory h.published.model,Assembly.acc h.published.model,
    Assembly.offset h.published.model,accExpectationsOf,artifactInputsOf,renderOf]
  cases gi.cfg.accumulator <;> rfl

theorem plain_helpers (ha : gi.cfg.accumulator = none) :
    prologue (partialCtxOfVerifier ar.output.out.model) = Solidity.routines (viewOf gi ar) := by
  rw [h.prologue_eq,rawFunctions]
  have hw : (renderOf gi ar.output).cfg.accumulator = none := ha
  rw [hw]
  rfl

theorem initial (ha : gi.cfg.accumulator = none) (o : Output) (q : Body) :
    mainGuardBlock ++ restOf gi ar o false q =
      Direct.before (viewOf gi ar) ++ q ++ Direct.after (viewOf gi ar) := by
  rw [restOf,plain,h.plain_helpers ha,Load.to_plan h.published.model]
  simp only [Direct.before,Solidity.routines,viewOf,List.append_assoc]

omit h in
theorem final_main (h' : FilePlan gi B.base z cfg) (v : Variant) :
    (result gi B.base B.pieces true (v.raw B)).second = rawMain gi B v := by
  change mainGuardBlock ++ restOf gi B.base B.pieces true (v.raw B) = _
  rw [restOf,release_body,h'.prologue_eq,Load.to_plan h'.published.model]
  rfl

end FilePlan

#assert_axioms plain [propext, Classical.choice, Quot.sound] native []
#assert_axioms release_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.helpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.prologue_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.plain_helpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.final_main [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
