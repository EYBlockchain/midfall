import Midfall.Compiler.Compile

/-! Common input and transport obligations, independent of the quotient
implementation. The layout comparison is structural, including every
range in the proof, even if the two VK sizes and code hashes differ. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

def wireCheck (r : Render p G₁ G₂ Gₜ) : Bool :=
  let layout := r.plan.proofLayout
  decide (p < 2^256) &&
  decide (layout.proofCptr = abiVerifyProofProofCptr) &&
  decide (layout.proofLen = (RepackedProofLayoutPlan.fromProofLayout layout).repackedLen) &&
  decide (layout.proofEnd = layout.proofCptr + layout.proofLen) &&
  decide (callSize r < 2^256)

theorem wireCheck_iff (r : Render p G₁ G₂ Gₜ) : wireCheck r = true ↔ WireFacts r := by
  simp only [wireCheck, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩
    exact ⟨a,b,c,d,e⟩
  · intro h
    exact ⟨⟨⟨⟨h.fieldBound, h.start⟩, h.width⟩, h.finish⟩, h.total⟩

deriving instance DecidableEq for ProofSection
deriving instance DecidableEq for ProofLookupCommitmentsLayout
deriving instance DecidableEq for ProofCalldataLayout

def sameLayout (o₁ o₂ : CertOut) : Bool :=
  decide (o₁.out.plan.proofLayout = o₂.out.plan.proofLayout)

theorem common_interface (gi : GenInput p G₁ G₂ Gₜ) {o₁ o₂ : CertOut}
    (h : sameLayout o₁ o₂ = true) : SameInterface (renderOf gi o₁) (renderOf gi o₂) :=
  ⟨rfl, rfl, rfl, rfl, of_decide_eq_true h⟩

structure Shared (gi : GenInput p G₁ G₂ Gₜ) (o : CertOut) : Prop where
  shape : Shape gi
  metadata : metadataCheck gi = true
  env : EnvAgrees gi.E gi.vk (renderOf gi o).pv (renderOf gi o).params (renderOf gi o).sG2gen
  key : LoweringV3.PayloadAgrees (renderOf gi o)
  layout : layoutCheck (renderOf gi o) = true
  wire : WireFacts (renderOf gi o)
  size : callSize (renderOf gi o) < 2^36

variable [DecidableEq G₂]

def checkShared (gi : GenInput p G₁ G₂ Gₜ) (o : CertOut) : Bool :=
  let r := renderOf gi o
  profileCheck gi && metadataCheck gi && environmentCheck r &&
    payloadCheck r && layoutCheck r && wireCheck r && decide (callSize r < 2^36)

theorem checkShared_iff (gi : GenInput p G₁ G₂ Gₜ) (o : CertOut) :
    checkShared gi o = true ↔ Shared gi o := by
  simp only [checkShared, Bool.and_eq_true, decide_eq_true_eq, profileCheck_iff,
    environmentCheck_iff, payloadCheck_iff, wireCheck_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩
    exact ⟨a,b,c,d,e,f,g⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨h.shape, h.metadata⟩, h.env⟩, h.key⟩, h.layout⟩, h.wire⟩, h.size⟩

theorem vm_shared {gi : GenInput p G₁ G₂ Gₜ} {fuel : Nat} {o : CertOut}
    (h : compileVm fuel gi = .ok o) : Shared gi o := by
  obtain ⟨_, hi, hm, _, _, hl, hs, he, hk, _⟩ := (compileVm_iff _ _ _).mp h
  exact ⟨(profileCheck_iff _).mp hi, hm, (environmentCheck_iff _).mp he, (payloadCheck_iff _).mp hk,
    hl, (compileVm_ok h).wire, hs⟩

#assert_axioms vm_shared [propext, Classical.choice, Quot.sound] native []
#assert_axioms wireCheck_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms common_interface [propext, Classical.choice, Quot.sound] native []
#assert_axioms checkShared_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator
