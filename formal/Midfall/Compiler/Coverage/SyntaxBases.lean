import Midfall.Compiler.Coverage.SyntaxAnchors
import Midfall.Compiler.Coverage.Flow.Model

/-! Public accumulator tails end exactly at the explicit instance count. -/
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


open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2
open Solidity (Artifact)
open Decider (Accepted Lowered)
open Constants

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂] {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {ar : Artifact}

private theorem saturating_le (j : Nat) : usizeSaturatingAdd j 12 ≤ j + 12 := by
  unfold usizeSaturatingAdd; split <;> omega

theorem fixed_zero (j : Nat) :
    (Generator.AccumulatorEncoding.new j 7 56).fixedScalarCount (j+12) = .ok 0 := by
  have hp : (Generator.AccumulatorEncoding.new j 7 56).fixedPayloadWords = .ok 12 := by kernel_rfl
  have ok : (Generator.AccumulatorEncoding.new j 7 56).validateForNumInstances (j+12) =
      .ok () := by
    unfold Generator.AccumulatorEncoding.validateForNumInstances
    rw [hp]
    simp only [bind,Except.bind]
    change (if usizeSaturatingAdd j 12 > j + 12 then _ else _) = _
    rw [ite_eq_right (not_lt.mpr (saturating_le j))]
    rfl
  unfold Generator.AccumulatorEncoding.fixedScalarCount
  rw [ok]
  simp only [hp, bind, Except.bind]
  change Except.ok (usizeSub (j+12) (usizeAdd j 12)) = _
  congr 1
  unfold usizeSub usizeAdd
  omega


def Built (gi : GenInput r G₁ G₂ Gₜ) (o : CertOut) :=
  Assembly (fun _ _ => o.out.qblocks) (artifactInputsOf gi o.fingerprint)
    gi.flags o.out.plan o.out.model

theorem assembled (h : Lowered gi ar) : Built gi ar.output := by
  have hm := Flow.built h
  unfold Flow.Built at hm
  exact assembly hm

omit [DecidableEq G₂] in
theorem Built.bases (h : Built gi out) (ha : Accepted gi) : out.out.model.accFixedBases = [] := by
  have he := Assembly.bases h
  suffices accFixedBasesOf (artifactInputsOf gi out.fingerprint) out.out.plan.vkMptr
      out.out.plan.vk = .ok [] by
    rw [he] at this
    exact Except.ok.inj this
  unfold accFixedBasesOf
  rcases ha.form with hc|hc
  · simp only [artifactInputsOf,hc]
  · obtain ⟨j,hj,hn,_⟩ := hc.acc
    simp only [artifactInputsOf,hj,← hn,fixed_zero]
    rfl

theorem pin_size {f : RenderFlags} (h : Decider.Placed f) : PinSize f.expectedQuotient := by
  rcases h with ⟨_,he⟩ | ⟨_,n,d,he,_,hn,_⟩
  · rw [he]; trivial
  · rw [he]
    exact lt_trans hn (by decide)

#assert_axioms fixed_zero [propext, Quot.sound] native []
#assert_axioms assembled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.bases [propext, Classical.choice, Quot.sound] native []
#assert_axioms pin_size [propext] native []

end Midfall.CheckedGenerator.Coverage.Syntax
