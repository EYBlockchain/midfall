import Midfall.Compiler.Input
import Midfall.Compiler.Transport

/-!
Validate every actual V3 payload word and environment field. This is
deliberately independent of the universal G1/G2 encoder premises of
`SupportedInput`. Correctness of the crypto and codecs as mathematical
implementations is still a separate theorem needed to interpret execution.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Yul

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

open Midfall.LoweringV3

/-- Compare the exact list of commitment byte strings, including its length.
    `decide` uses propositional byte equality rather than a hash. -/
def payloadCheck (r : Render p G₁ G₂ Gₜ) : Bool :=
  headerCheck r &&
  decide (11 ≤ r.pv.vk.constants.length) &&
  decide (vkG1Words r.pv vkG1BaseSlot = r.E.g1.toEip P.g₁) &&
  decide (vkG2Words r.pv vkG2BaseSlot = r.encG2 P.g₂) &&
  decide (vkG2Words r.pv vkNegSG2BaseSlot = r.encG2 r.sG2gen⁻¹) &&
  decide (r.pv.vk.fixedComms.map LoweringV3.g1WordsBytes =
    r.vk.fixedCommitments.toList.map r.E.g1.toEip) &&
  decide (r.pv.vk.permutationComms.map LoweringV3.g1WordsBytes =
    r.vk.permutation.commitments.toList.map r.E.g1.toEip)

theorem payloadCheck_iff (r : Render p G₁ G₂ Gₜ) :
    payloadCheck r = true ↔ LoweringV3.PayloadAgrees r := by
  simp only [payloadCheck, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hh, len⟩, g1⟩, g2⟩, neg⟩, fixed⟩, perm⟩
    simp only [headerCheck, LoweringV3.payloadScalarsB, List.all_cons, List.all_nil,
      id_eq, Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨hd, hn, hk, hi, hw, hwi, hwl, ha, _⟩ := hh
    exact ⟨hd, hn, hk, hi, hw, hwi, hwl, ha, g1, g2, neg, fixed, perm, len⟩
  · intro h
    refine ⟨⟨⟨⟨⟨⟨?_, h.constantsLength⟩, h.g1Base⟩, h.g2Base⟩, h.negSG2⟩,
      h.fixedComms⟩, h.permutationComms⟩
    simp only [headerCheck, LoweringV3.payloadScalarsB, List.all_cons, List.all_nil,
      id_eq, Bool.and_eq_true, beq_iff_eq]
    exact ⟨h.digest, h.numInstances, h.k, h.nInv, h.omega, h.omegaInv, h.omegaInvToL,
      h.accWords, trivial⟩

variable [DecidableEq G₂]

/-- The domain checks operate on actual rendered offsets and parameters. -/
def environmentCheck (r : Render p G₁ G₂ Gₜ) : Bool :=
  decide (p = frModulusConstant) &&
  decide (Halo2.divCeil (Halo2.divCeil r.E.field.numBits 8) 2 = 16) &&
  decide (r.vk.domain.n = 2 ^ r.vk.domain.k) &&
  decide (r.vk.domain.k = r.pv.k) &&
  decide (r.vk.domain.barycentricWeight = ((2 ^ r.vk.domain.k : ℕ) : Fr p)⁻¹) &&
  decide (r.vk.domain.omegaInv * r.vk.domain.omega = 1) &&
  rootCheck r.vk.domain.omega r.vk.domain.k &&
  decide (r.pv.numNegLagranges = r.vk.cs.blindingFactors.toOption.getD 0 + 1) &&
  decide (r.params.nG2Prepared = P.g₂⁻¹) &&
  decide (r.params.sG2Prepared = r.sG2gen) &&
  decide ((r.pv.vk.constants.getD 0 ("", 0)).2 = frWord r.vk.transcriptRepr)

theorem environmentCheck_iff (r : Render p G₁ G₂ Gₜ) :
    environmentCheck r = true ↔ EnvAgrees r.E r.vk r.pv r.params r.sG2gen := by
  simp only [environmentCheck, Bool.and_eq_true, decide_eq_true_eq, rootCheck_iff, and_assoc]
  constructor
  · rintro ⟨p', w, n, k, b, inv, root, neg, g₂, s, d⟩
    rw [← n] at root
    exact ⟨p', w, ⟨n, k⟩, b, inv, root, neg, g₂, s, d⟩
  · intro h
    refine ⟨h.modulus, h.truncWidth, h.domainN.1, h.domainN.2, h.baryWeight, h.omegaInvMul,
      ?_, h.negLagranges, h.nG2, h.sG2, h.vkDigestWord⟩
    rw [← h.domainN.1]
    exact h.omegaOrder

def layoutCheck (r : Render p G₁ G₂ Gₜ) : Bool :=
  r.plan.memory.map.wellFormedBool && r.plan.memory.validate.isOk

omit [DecidableEq G₂] in
theorem supported_of_checks {gi : GenInput p G₁ G₂ Gₜ} {o : CertOut}
    (hs : Shape gi) (hl : layoutCheck (renderOf gi o) = true) :
    SupportedV2 (renderOf gi o) := by
  exact {
    advice := hs.advice, instShape := hs.instShape, noRotInst := hs.wf.instanceRotZero
    singlePhase := hs.wf.singlePhase, hLimbs := hs.wf.domainConsistent.2
    vkPoints := hs.points, layout := Bool.and_eq_true _ _ |>.mp hl
    production := hs.production, wf := hs.wf, noAcc := hs.noAcc
    embeddedQuotient := hs.embedded, separateVk := hs.separate }

/-- No input profile, codec, program, or validity premises are supplied.
    The checker must verify every finite field of the actual output. -/
theorem valid_of_checks {gi : GenInput p G₁ G₂ Gₜ} {o : CertOut} {fuel : Nat}
    (hg : Generates gi o) (hin : profileCheck gi = true)
    (hl : layoutCheck (renderOf gi o) = true)
    (he : environmentCheck (renderOf gi o) = true)
    (hk : payloadCheck (renderOf gi o) = true)
    (hp : programChecks fuel (renderOf gi o) = true) :
    ValidV3 (renderOf gi o) := by
  simp only [programChecks, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨hok, hgas⟩, hfree⟩, hexit⟩, hfit⟩, hw⟩ := hp
  exact {
    generated := generated_of hg
    inputs := ⟨rfl, rfl, rfl, rfl⟩
    program := ⟨hok, ⟨fuel, hgas⟩, ⟨fuel, hfree⟩, ⟨fuel, hexit⟩,
      LoweringV3.programFitB_eq_true_iff.mp hfit⟩
    noWriters := ⟨fuel, hw⟩
    env := (environmentCheck_iff _).mp he
    payload := (payloadCheck_iff _).mp hk
    supported := supported_of_checks ((profileCheck_iff _).mp hin) hl }

#assert_axioms payloadCheck_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms environmentCheck_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms supported_of_checks [propext, Classical.choice, Quot.sound] native []
#assert_axioms valid_of_checks [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator
