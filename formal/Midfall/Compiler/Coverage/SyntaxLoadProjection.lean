import Midfall.Compiler.Coverage.SyntaxLoadScope
import Midfall.Compiler.Coverage.SyntaxFence

/-! Project all splice points of the key-loading and assembly helper blocks from the allocation and accepted configuration. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Load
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


structure Values (ctx : PartialCtx) : Prop where
  base : Envelope.Release ctx
  words : Fits ctx
  scalar : ctx.scalarInvScratchMptr < 2^256
  final : ctx.finalPairingScratchMptr = 4672
  batch : ctx.accumulatorPairingBatchMptr = 4096
  acc : ctx.expectedHasAccumulator = true →
    Carry.Tail ctx ∧ ctx.expectedAccOffset * 32 < 2^256 ∧ ctx.accMsmScratch < 2^256

omit [DecidableEq G₂] in
theorem to_plan (b : Built gi out) :
    let ctx := partialCtxOfVerifier out.out.model
    code ctx ctx.expectedHasAccumulator = emitVkLoading (renderOf gi out).pv := by
  simp only [code,emitVkLoading,Render.pv,renderOf,planViewOf,planViewWithAccumulator,
    partialCtxOfVerifier,Assembly.proofLen b,Assembly.accWord b,Assembly.acc b,Assembly.offset b,
    Assembly.limbs b,Assembly.bits b,artifactInputsOf,accExpectationsOf,accWordsOfEncoding]
  cases gi.cfg.accumulator <;> rfl

omit [DecidableEq G₂] in
theorem values (a : Accepted gi) (p : Published gi ar) (g : Origin z ar.output.out.plan cfg)
    (s : Small z) (hn : gi.cfg.numInstances = z.n) (hk : gi.vk.domain.k < 64) :
    Values (partialCtxOfVerifier ar.output.out.model) := by
  let m := ar.output.out.model
  have b := p.model
  have hr := Envelope.release a b
  have hi := s.count
  have he := s.edge
  have hlen : m.proofLen < 2^256 := by
    rw [show m.proofLen = _ from Assembly.proofLen b,g.offsets]
    change z.offsets.proofEnd - z.pc < _
    rw [z.stop_eq]
    have := s.stop
    omega
  have hx : m.memory.accMsmScratch < 2^256 := by
    rw [show m.memory = _ from Assembly.memory b,(Limits.at_end g).2]
    unfold alignUp; omega
  have ht : m.memory.scalarInvScratchMptr < 2^256 := by
    rw [show m.memory = _ from Assembly.memory b,g.memory]
    change pn (atOffset z.v) - 256 < _
    rw [Flow.pn_offset]
    have := z.evals_le
    have := z.v_le
    unfold Flow.Site.edge at he
    omega
  refine ⟨hr,?_,ht,?_,?_,?_⟩
  · constructor
    all_goals simp only [partialCtxOfVerifier,Assembly.instances b,Assembly.k b,Assembly.accWord b,
      Assembly.offset b,Assembly.limbs b,Assembly.bits b,artifactInputsOf,hn]
    · omega
    · omega
    · split <;> decide
    · rcases a.form with hc|hc
      · rw [accExpectationsOf,hc]; exact show 0 < 2^256 by decide
      · obtain ⟨j,hj,hc,_⟩ := hc.acc
        rw [accExpectationsOf,hj]
        change j < _
        omega
    · rcases a.form with hc|hc
      · rw [accExpectationsOf,hc]; exact show 0 < 2^256 by decide
      · obtain ⟨j,hj,_,_⟩ := hc.acc
        rw [accExpectationsOf,hj]; exact show 7 < 2^256 by decide
    · rcases a.form with hc|hc
      · rw [accExpectationsOf,hc]; exact show 0 < 2^256 by decide
      · obtain ⟨j,hj,_,_⟩ := hc.acc
        rw [accExpectationsOf,hj]; exact show 56 < 2^256 by decide
    · exact hlen
    · omega
  · change m.memory.finalPairingScratchMptr = _
    rw [show m.memory = _ from Assembly.memory b,g.memory]; rfl
  · change m.memory.accumulatorPairingBatchMptr = _
    rw [show m.memory = _ from Assembly.memory b,g.memory]; rfl
  · intro ha
    have hh := ha
    simp only [partialCtxOfVerifier,Assembly.acc b,accExpectationsOf,artifactInputsOf] at hh
    rcases a.form with hc|hc
    · rw [hc] at hh; contradiction
    · obtain ⟨j,hj,hc,_⟩ := hc.acc
      refine ⟨⟨hr,ha,?_,?_,?_,p.fixed⟩,?_,hx⟩
      all_goals simp only [partialCtxOfVerifier,Assembly.bits b,Assembly.limbs b,
        Assembly.carried b,Assembly.offset b,accExpectationsOf,artifactInputsOf,hj]
      all_goals first | rfl | (change j * 32 < _; omega)

#assert_axioms to_plan [propext, Classical.choice, Quot.sound] native []
#assert_axioms values [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Load
