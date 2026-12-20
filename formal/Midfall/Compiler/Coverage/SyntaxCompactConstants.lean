import Midfall.Compiler.Coverage.SyntaxPackage
import Midfall.Compiler.Coverage.SyntaxFence

/-! The standalone QVM model carries exactly the unpinned constant table of the same memory plan. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax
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
  {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {ar : Artifact}

open Constants
open Evaluator (compactModel)
open Source (Header)

variable {X Y : Type} {blocks : Blocks X Y} {i : ArtifactBuildInputs} {f : RenderFlags}
    {m : Model} {l' : LoweringPlan X Y}

theorem Assembly.expected_compact (a : Assembly blocks i f l' m) (hs : f.separate = true)
    (hm : Fits (partialCtxOfVerifier m)) (acc : Option Generator.AccumulatorEncoding) :
    (head (partialCtxOfVerifier m) (expectedVkCodehashOf l'.vk) none []).constants =
      LoweringV3.expectedConsts (planViewOf l' m acc) {m with quotientExternal := none} ++ [] := by
  have hv := (a.key hs).1
  simp only [head,Header.constants,positions,costs,standardTable,
    calldataTable,keyMemoryTable,challengesTable,evaluationsTable,scratchTable,
    commitmentsTable,gasTable,carryTable,LoweringV3.expectedConsts,
    planViewOf,planViewWithAccumulator,partialCtxOfVerifier,
    hv,a.memory,a.vkLen,(a.proof_addr hm).1,(a.proof_addr hm).2,a.numInstanceCptr,a.instanceCptr,
    List.append_assoc]
  rfl

theorem Published.compact_readable (h : Published gi (.qvm out)) (q : PlannedQuotient) :
    Readable (partialCtxOfVerifier (compactModel out q).out.model)
      (expectedVkCodehashOf out.out.plan.vk) none [] := by
  have t := h.printable
  refine ⟨?_,t.authorized,t.payload,rfl,True.intro,t.extras,t.valid⟩
  exact ⟨t.proofLenCptr,
    t.proofCptr,
    t.numInstanceCptr,
    t.instanceCptr,
    t.transcriptMptr,
    t.returnMptr,
    t.vkMptr,
    t.vkDigestMptr,
    t.numInstancesMptr,
    t.kMptr,
    t.nInvMptr,
    t.omegaMptr,
    t.omegaInvMptr,
    t.omegaInvToLMptr,
    t.hasAccumulatorMptr,
    t.accOffsetMptr,
    t.numAccLimbsMptr,
    t.numAccLimbBitsMptr,
    t.g1BaseMptr,
    t.g2BaseMptr,
    t.negSG2BaseMptr,
    t.challengeMptr,
    t.thetaMptr,
    t.betaMptr,
    t.gammaMptr,
    t.trashChallengeMptr,
    t.yMptr,
    t.xMptr,
    t.x1Mptr,
    t.x2Mptr,
    t.x3Mptr,
    t.x4Mptr,
    t.fComMptr,
    t.piMptr,
    t.accLhsMptr,
    t.accRhsMptr,
    t.xNMptr,
    t.xNMinus1InvMptr,
    t.lLastMptr,
    t.lBlindMptr,
    t.l0Mptr,
    t.instanceEvalMptr,
    t.quotientEvalMptr,
    t.quotientMptr,
    t.fEvalMptr,
    t.vMptr,
    t.finalComMptr,
    t.pairingLhsMptr,
    t.pairingRhsMptr,
    t.rotPointsMptr,
    t.x1PowersMptr,
    t.qComMptr,
    t.qEvalSetMptr,
    t.qEvalCptrMptr,
    t.g1IdentityMptr,
    t.reversedEvalsMptr,
    t.selectorAccMptr,
    t.quotientReturnMptr,
    t.batchInvScratchMptr,
    t.lagrangeDenomsMptr,
    t.traceU256Mptr,
    t.adviceCommsMptrBase,
    t.lookupMCommsMptrBase,
    t.permZCommsMptrBase,
    t.lookupHelperCommsMptrBase,
    t.lookupZCommsMptrBase,
    t.trashcanCommsMptrBase,
    t.quotientLimbCommsMptrBase,
    t.g1addGas,
    t.g1msmGas1pair,
    t.pairingGas2pair,
    t.modexpGas,
    t.g1msmGasSmoke,
    t.accRhsMsmGas⟩

theorem Published.compact (h : Published gi (.qvm out)) (hs : gi.flags.separate = true)
    (q : PlannedQuotient) :
    Solidity.Parameters (renderOf gi (compactModel out q)).pv (compactModel out q).out.model [] := by
  refine ⟨?_,h.params.2⟩
  rw [(h.compact_readable q).inlining]
  have he := Assembly.expected_compact h.model hs h.printable.toFits gi.cfg.accumulator
  exact he

#assert_axioms Assembly.expected_compact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Published.compact_readable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Published.compact [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
