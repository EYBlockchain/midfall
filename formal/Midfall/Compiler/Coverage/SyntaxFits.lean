import Midfall.Compiler.Coverage.SyntaxBounds

/-! Physical template defaults and proof-layout fields at every emitted slot. -/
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

variable {blocks : Vm.Plan → Bool → QuotientComputationBlocks}
    {i : ArtifactBuildInputs} {f : RenderFlags} {m : Model}

namespace Limits

theorem gas {n : Nat} (h : n < 2^108) : Yul.g1MsmGasPairs n < 2^256 := by
  have htable : ∀ d ∈ g1MsmDiscount, d ≤ 1000 := by decide +kernel
  have hdisc : g1MsmDiscount.getD (n-1) g1MsmMaxDiscount ≤ 1000 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : g1MsmDiscount[n-1]? with
    | none => decide
    | some d => exact htable d (List.mem_of_getElem? e)
  have bound := Nat.mul_le_mul_left (n*12000) hdisc
  rw [Yul.g1MsmGasPairs,g1MultiplicationCost,msmMultiplier]
  omega

theorem smoke_gas (a : Assembly blocks i f l m) (g : Origin z l cfg) (s : Small z)
    (c : Reserve cfg) : m.constructorG1msmSmokeGas < 2^256 := by
  have h := a.smoke
  unfold constructorG1msmSmokeGasOf at h
  split at h
  · cases h
  · unfold g1msmGas at h
    split at h
    · cases h
    · rw [← Except.ok.inj h]
      exact gas (lt_of_le_of_lt (Nat.div_le_self ..) (smoke_bound g s c))

theorem rhs_gas (a : Assembly blocks i f l m) (hb : m.accFixedBases = []) :
    m.accRhsMsmGas < 2^256 := by
  have h := a.rhs
  rw [accRhsMsmGasOf,hb] at h
  split at h
  · change Except.ok (Yul.g1MsmGasPairs 1) = _ at h
    rw [← Except.ok.inj h]
    exact gas (by decide)
  · rw [← Except.ok.inj h]; decide

theorem vk_front (g : Origin z l cfg) (j : Nat) (hj : j ≤ 31) (s : Small z) :
    Offset (l.memory.vkMptr.add j) := by
  have h := s.edge
  have := z.evals_le
  have := z.v_le
  unfold Flow.Site.edge at h
  rw [g.addresses.vk,Flow.offset_add]
  exact offset (by omega)

theorem minima (g : Origin z l cfg) :
    128 ≤ ptrAddr l.memory.g1IdentityMptr ∧ 128 ≤ l.memory.transcriptMptr := by
  rw [g.addresses.g1Identity,g.addresses.transcript]
  change 128 ≤ pn (atOffset _) ∧ _
  rw [Flow.pn_offset]
  omega

end Limits

theorem Assembly.fits (a : Assembly blocks i f l m) (g : Origin z l cfg)
    (s : Small z) (c : Reserve cfg) (hb : m.accFixedBases = []) :
    Constants.Fits (partialCtxOfVerifier m) := by
  have u := g.addresses
  have b := g.scratch
  have edge := s.edge
  have stop := s.stop
  have rot := s.rotation
  have count := s.count
  have evals := z.evals_le
  have vk := z.v_le
  have com := z.s.length_commitments
  unfold Flow.Site.edge at edge
  have pc : m.proofCptr = ptrCalldata (valueFromNat 100) := by
    rw [a.proof,g.offsets]
    change ptrCalldata (valueFromNat z.pc) = _
    rw [s.pc]
  constructor
  all_goals simp only [partialCtxOfVerifier,a.memory,a.header,a.template,pc,
    a.numInstanceCptr,a.instanceCptr,g.offsets,z.stop_eq]
  · exact (Offset.of_eq (n := 68) rfl (by decide)).1
  · exact Limits.at_call (by decide)
  · omega
  · omega
  · rw [u.transcript]; decide
  · rw [Limits.reply g]; decide
  · rw [u.vk]; exact Limits.offset (by omega)
  · exact Limits.vk_front g vkHeaderTemplateSlotsDefault.vkDigest (by decide) s
  · exact Limits.vk_front g vkHeaderTemplateSlotsDefault.numInstances (by decide) s
  · exact Limits.vk_front g vkHeaderTemplateSlotsDefault.k (by decide) s
  · exact Limits.vk_front g vkHeaderTemplateSlotsDefault.nInv (by decide) s
  · exact Limits.vk_front g vkHeaderTemplateSlotsDefault.omega (by decide) s
  · exact Limits.vk_front g vkHeaderTemplateSlotsDefault.omegaInv (by decide) s
  · exact Limits.vk_front g vkHeaderTemplateSlotsDefault.omegaInvToL (by decide) s
  · exact Limits.vk_front g vkHeaderTemplateSlotsDefault.hasAccumulator (by decide) s
  · exact Limits.vk_front g vkHeaderTemplateSlotsDefault.accOffset (by decide) s
  · exact Limits.vk_front g vkHeaderTemplateSlotsDefault.numAccLimbs (by decide) s
  · exact Limits.vk_front g vkHeaderTemplateSlotsDefault.numAccLimbBits (by decide) s
  · exact Limits.vk_front g vkHeaderTemplateSlotsDefault.g1Base (by decide) s
  · exact Limits.vk_front g vkHeaderTemplateSlotsDefault.g2Base (by decide) s
  · exact Limits.vk_front g vkHeaderTemplateSlotsDefault.negSG2Base (by decide) s
  · rw [Limits.challenge g]; apply Limits.offset; unfold alignUp; omega
  · rw [u.theta]; exact Limits.offset (by omega)
  · rw [u.beta]; exact Limits.offset (by omega)
  · rw [u.gamma]; exact Limits.offset (by omega)
  · rw [u.trashChallenge]; exact Limits.offset (by omega)
  · rw [u.y]; exact Limits.offset (by omega)
  · rw [u.x]; exact Limits.offset (by omega)
  · rw [u.x1]; exact Limits.offset (by omega)
  · rw [u.x2]; exact Limits.offset (by omega)
  · rw [u.x3]; exact Limits.offset (by omega)
  · rw [u.x4]; exact Limits.offset (by omega)
  · rw [u.fCom]; exact Limits.offset (by omega)
  · rw [u.pi]; exact Limits.offset (by omega)
  · rw [u.accLhs]; exact Limits.offset (by omega)
  · rw [u.accRhs]; exact Limits.offset (by omega)
  · rw [u.xN]; exact Limits.offset (by omega)
  · rw [u.xNMinus1Inv]; exact Limits.offset (by omega)
  · rw [u.lLast]; exact Limits.offset (by omega)
  · rw [u.lBlind]; exact Limits.offset (by omega)
  · rw [u.l0]; exact Limits.offset (by omega)
  · rw [u.instanceEval]; exact Limits.offset (by omega)
  · rw [u.quotientEval]; exact Limits.offset (by omega)
  · rw [u.quotient]; exact Limits.offset (by omega)
  · rw [u.fEval]; exact Limits.offset (by omega)
  · rw [u.v]; exact Limits.offset (by omega)
  · rw [u.finalCom]; exact Limits.offset (by omega)
  · rw [u.pairingLhs]; exact Limits.offset (by omega)
  · rw [u.pairingRhs]; exact Limits.offset (by omega)
  · rcases u.rotPoints with e|e
    · rw [e]; exact Limits.offset (by omega)
    · rw [e]; apply Limits.offset
      unfold Spill.start
      have := Limits.trace_small g s c
      omega
  · rcases u.x1Powers with e|e
    · rw [e]; exact Limits.offset (by omega)
    · rw [e]; apply Limits.offset
      unfold Spill.powers Spill.start
      have := Limits.trace_small g s c
      rw [g.spill]
      have hr := c.rot
      omega
  · rw [u.qCom]; exact Limits.offset (by omega)
  · rcases u.qEvalSet with e|e
    · rw [e]; exact Limits.offset (by omega)
    · rw [e]; apply Limits.offset
      unfold Spill.evals Spill.powers Spill.start
      have := Limits.trace_small g s c
      rw [g.spill]
      have hr := c.rot
      have hx := c.x1
      omega
  · rw [u.qEvalCptr]; exact Limits.offset (by omega)
  · rw [u.g1Identity]; exact Limits.offset (by omega)
  · rw [u.reversedEvals]; exact Limits.offset (by omega)
  · rw [b.selector]; unfold Flow.selBase alignUp; omega
  · rw [b.qreturn]; decide
  · rw [b.batch]; unfold Flow.selBase alignUp; omega
  · rw [b.denoms]; unfold Flow.lagBase Flow.selBase alignUp; omega
  · exact Limits.trace_bound g s c
  · rw [u.adviceComms]; exact Limits.offset (by omega)
  · rw [u.lookupMComms]; exact Limits.offset (by omega)
  · rw [u.permZComms]; exact Limits.offset (by omega)
  · rw [u.lookupHelperComms]; exact Limits.offset (by omega)
  · rw [u.lookupZComms]; exact Limits.offset (by omega)
  · rw [u.trashcanComms]; exact Limits.offset (by omega)
  · rw [u.quotientLimbComms]; exact Limits.offset (by omega)
  · decide
  · decide
  · decide
  · decide
  · exact Limits.smoke_gas a g s c
  · exact Limits.rhs_gas a hb

#assert_axioms Limits.gas [propext, Quot.sound] native []
#assert_axioms Limits.minima [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.fits [propext, Classical.choice, Quot.sound] native []
end Midfall.CheckedGenerator.Coverage.Syntax
