import Midfall.Compiler.Coverage.SyntaxPlan
import Midfall.Compiler.Coverage.Flow.Projection

/-! Bounds for printing ABI positions, the key, challenges and trace offsets. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Midfall.LoweringV2 (Model)
open Midfall.LoweringV3 (cAddr)
open Midfall.Generator.QuotientFold Midfall.Generator.Certified
open Flow (Origin)
open Layout (atOffset)
open PlanNew (pn)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}

structure Small (z : Flow.Site) : Prop where
  pc : z.pc = 100
  stop : z.stop + 32 < 2^128
  edge : z.edge < 2^100
  count : z.n < 2^31
  rotation : z.s.rotation.natAbs ≤ 2^31
  selectors : z.s.simple ≤ 128
  quotient : z.s.quotient ≤ 8
  words : WirePlan.words z.s z.n z.k ≤ z.n + 8400

theorem small {v : Key} {n b k len : Nat} {cs : Array Nat}
    (h : Initial v n b cs) (hk : k ≤ 2000) (hl : len < 2^96) :
    Small (Flow.ofInput v n b cs k len) := by
  have ht := h.top_bound hk
  have hi := h.dimensions.publicSize
  have hp := h.commitments
  have he := h.evals
  have hb := h.dimensions.blind.2
  have hq : (schedule v b cs).quotient ≤ 8 := by
    change v.csDegree - 1 ≤ 8
    have := h.dimensions.degree
    omega
  refine ⟨rfl,?_,?_,hi,?_,h.key.selectors.trans h.dimensions.fixed,hq,
    WirePlan.word_bound _ _ _ h.dimensions.advice he.le hp hq hk⟩
  · simp only [Flow.Site.stop,Flow.Site.q,Flow.Site.afterEval,Flow.Site.afterCom,Flow.ofInput,
      show abiVerifyProofProofCptr = 100 from rfl]
    omega
  · simp only [Flow.Site.edge,Flow.Site.a,Flow.Site.evals,Flow.Site.t,Flow.Site.v,Flow.ofInput,alignUp]
    omega
  · change (-((b : Int)+1)).natAbs ≤ 2^31
    omega

/-- Bounds used by printing. Scratch-size requirements are deliberately
independent of the semantic role of the allocation. -/
structure Reserve (cfg : VerifierMemoryLayoutConfig) : Prop where
  state : cfg.quotientStateWords < 2^96
  stack : cfg.quotientStackWords < 2^96
  source : cfg.pcs.qEvalSourceTableWords < 2^96
  trace : cfg.pcs.qComTraceMsm.inputBytes < 2^96
  final : cfg.pcs.finalMsm.inputBytes < 2^96
  carried : cfg.accMsmTerms < 2^96
  rot : cfg.pcs.rotPointsWords < 2^96
  x1 : cfg.pcs.x1PowersWords < 2^96
  qeval : cfg.pcs.qEvalSetWords < 2^96

namespace Limits

theorem offset {n : Nat} (h : n < 2^128) : Offset (atOffset n) :=
  (Offset.of_eq rfl h).1

theorem at_call {n : Nat} (h : n < 2^128) :
    Offset (ptrCalldata (valueFromNat n)) := (Offset.of_eq rfl h).1

theorem challenge (g : Origin z l cfg) :
    l.memory.challengeMptr = atOffset (alignUp (z.v + z.bytes) 32) := by
  rw [g.memory,g.bytes]
  change atOffset (alignUp (pn (atOffset z.v) + l.vk.len) 32) = _
  rw [Flow.pn_offset]

theorem reply (g : Origin z l cfg) : l.memory.verifierReturnMptr = 4096 := by
  rw [g.memory]; rfl

theorem smoke (g : Origin z l cfg) :
    l.memory.constructorG1msmSmokeInputBytes = natMaximumNonempty 160
      [cfg.pcs.qComTraceMsm.inputBytes,cfg.pcs.finalMsm.inputBytes,cfg.accMsmTerms*160,
       (z.s.quotient+z.s.simple)*160] := by
  rw [g.memory]; rfl

theorem at_end (g : Origin z l cfg) :
    l.memory.constructorG1msmSmokeScratchMptr = alignUp z.edge 32 ∧
    l.memory.accMsmScratch = alignUp (max z.edge 28672) 32 := by
  let k := Generator.commitmentG1Count (z.s.metadata.setNumPointSets z.k)
  have e : pn l.memory.commsMptrBase + k * 128 = z.edge := by
    rw [g.addresses.comms,Flow.pn_offset,Flow.Site.edge,← Flow.commitment_count _ z.k,Nat.mul_comm 128]
  rw [← e,g.memory]
  constructor <;> kernel_rfl

theorem highest {x n : Nat} {xs : List Nat} (h : x < n)
    (hs : ∀ i ∈ xs, i < n) : natMaximumNonempty x xs < n := by
  induction xs generalizing x with
  | nil => exact h
  | cons y ys ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp hs
    exact ih (max_lt h a) b

theorem smoke_bound (g : Origin z l cfg) (s : Small z) (c : Reserve cfg) :
    l.memory.constructorG1msmSmokeInputBytes < 2^108 := by
  have := c.trace
  have := c.final
  have := c.carried
  have := s.selectors
  have := s.quotient
  rw [smoke g]
  apply highest (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  omega

def traceEnd (z : Flow.Site) (cfg : VerifierMemoryLayoutConfig) (m : VerifierMemoryLayout) :=
  let v := pn m.vkMptr
  let meta_ := z.s.metadata.setNumPointSets z.k
  let challenge := meta_.challengeIndices.length * Generator.wordBytes
  let d := alignUp (v + z.bytes) Generator.wordBytes
  let t := alignUp (d+challenge) Generator.wordBytes
  let c := Layout.config z.s z.n z.k cfg
  alignUp (natMaximumNonempty (m.constructorSmokeScratchMptr + Generator.pairingTwoPairBytes)
    [m.transcriptMptr + c.transcriptWords * 32,m.pcsPairingScratchMptr + pcsStaticWorkingWords * 32,
     m.verifierReturnMptr + 32,m.quotientReturnMptr + (2+meta_.numSimpleSelectors)*32,
     m.finalPairingScratchMptr + pairingStaticWorkingWords * 32,
     m.scalarInvScratchMptr + Generator.modexpFrameBytes,v + z.bytes,d + challenge,
     t + 52 * 32,
     pn m.g1IdentityMptr + 128,pn m.reversedEvalsMptr + meta_.numEvals * 32,
     pn m.commsMptrBase + Generator.commitmentG1Count meta_ * 128,
     m.selectorAccMptr + meta_.numSimpleSelectors * 32,
     m.batchInvertScratchMptr + batchInvertScratchBytes meta_ c.numInstances,
     m.lagrangeDenomsMptr + batchInvertInputWords meta_ c.numInstances * 32,
     m.quotientStackMptr + Nat.max (c.quotientStackWords * 32) 192,
     m.pcsQEvalSourceTableMptr + c.pcs.qEvalSourceTableWords * 32,
     m.pcsQComTraceScratchMptr + c.pcs.qComTraceMsm.inputBytes,
     m.pcsFinalMsmScratchMptr + c.pcs.finalMsm.inputBytes,
     m.constructorG1msmSmokeScratchMptr + m.constructorG1msmSmokeInputBytes,
     m.accMsmScratch + c.accMsmTerms * 160,
     m.accumulatorPairingBatchMptr + accumulatorPairingBatchHashBytes]) 32

theorem trace (g : Origin z l cfg) : l.memory.traceU256Mptr = traceEnd z cfg l.memory := by
  rw [g.memory]
  unfold traceEnd
  rw [g.bytes]
  kernel_rfl

#assert_axioms small [propext, Classical.choice, Quot.sound] native []
#assert_axioms challenge [propext, Classical.choice, Quot.sound] native []
#assert_axioms reply [propext, Classical.choice, Quot.sound] native []
#assert_axioms smoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms at_end [propext, Classical.choice, Quot.sound] native []
#assert_axioms smoke_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms trace [propext, Classical.choice, Quot.sound] native []

theorem trace_small (g : Origin z l cfg) (s : Small z) (c : Reserve cfg) :
    l.memory.traceU256Mptr < 2^120 := by
  have low : l.memory.constructorSmokeScratchMptr = 4096 ∧
      l.memory.pcsPairingScratchMptr = 4096 ∧ l.memory.finalPairingScratchMptr = 4672 ∧
      l.memory.accumulatorPairingBatchMptr = 4096 ∧
      l.memory.scalarInvScratchMptr = z.v - 256 := by
    rw [g.memory]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    change pn (atOffset z.v) - 256 = _
    rw [Flow.pn_offset]
  have lt (n : Nat) (hn : n < 2^116) : alignUp n 32 < 2^120 := by
    unfold alignUp; omega
  rw [trace g]
  unfold traceEnd
  apply lt
  apply highest (by rw [low.1]; decide)
  have a := g.addresses
  have b := g.scratch
  have e := at_end g
  have q : batchInvertInputWords (z.s.metadata.setNumPointSets z.k) z.n ≤
      z.n + z.s.rotation.natAbs + 2 := by
    rw [batchInvertInputWords,show (z.s.metadata.setNumPointSets z.k).rotationLast =
      z.s.rotation from rfl]
    split <;> omega
  have state := c.state
  have stack := c.stack
  have source := c.source
  have traceCost := c.trace
  have final := c.final
  have carried := c.carried
  have rotate := s.rotation
  have selectors := s.selectors
  have count := s.count
  have words := s.words
  have edge := s.edge
  have smoke' := smoke_bound g s c
  have va := z.v_le
  have ev := z.evals_le
  unfold Flow.Site.edge at edge
  have mt : (z.s.metadata.setNumPointSets z.k).numSimpleSelectors = z.s.simple := rfl
  have mc : (z.s.metadata.setNumPointSets z.k).challengeIndices.length = 0 := rfl
  have me : (z.s.metadata.setNumPointSets z.k).numEvals = z.s.evals.length := rfl
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,
    Layout.config,low.2.1,low.2.2.1,low.2.2.2.1,low.2.2.2.2,
    a.transcript,a.vk,reply g,b.qreturn,mt,mc,me,show Generator.wordBytes = 32 from rfl,
    Nat.zero_mul,Flow.pn_offset,a.g1Identity,a.reversedEvals,a.comms,
    Flow.commitment_count,b.selector,b.batch,b.denoms,Flow.scratch_bytes,b.stack,b.pcsSource,
    b.pcsTrace,b.pcsFinal,e.1,e.2,Flow.Site.edge,
    show pcsStaticWorkingWords = 32 from rfl,show pairingStaticWorkingWords = 25 from rfl,
    show Generator.modexpFrameBytes = 192 from rfl,
    show accumulatorPairingBatchHashBytes = 576 from rfl,
    show Nat.max = max from rfl, Flow.stackBase,Flow.tmpBase,Flow.selBase,Flow.lagBase,alignUp]
  repeat' apply And.intro
  all_goals omega

theorem trace_bound (g : Origin z l cfg) (s : Small z) (c : Reserve cfg) :
    l.memory.traceU256Mptr < 2^128 := lt_trans (trace_small g s c) (by decide)

#assert_axioms trace_small [propext, Classical.choice, Quot.sound] native []
#assert_axioms trace_bound [propext, Classical.choice, Quot.sound] native []
end Limits
end Midfall.CheckedGenerator.Coverage.Syntax
