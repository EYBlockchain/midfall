import Midfall.Compiler.Compact.Sums

/-! Specialize the only two uses of the basis in VK construction separately.
The prefix observes the unweighted sum, and the body observes the
omega-weighted sum. The fingerprint retains the original basis length.
Every original check and error case is preserved. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Compact

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {a : Sums G₁}

abbrev Preamble := Word256 × Word256 × Word256 × Word256 × Word256

def single {A B : Type} (i : VerifierBuildInputs r A B) (g : A) : VerifierBuildInputs r A B :=
  {i with params := {i.params with gLagrange := [g]}}

def baseKey (gi : GenInput r G₁ G₂ Gₜ) (a : Sums G₁) (m : ConstraintSystemMeta) :
    Except Fault Halo2VerifyingKey := do
  let i := buildInputsOf gi m
  let pre ← generateBaseVkPrefix (P := P) (single i a.baseSum)
  generateBaseVkBody (P := P) gi.codecs (single i a.tauSum) pre

theorem prefix_eq (h : a.Matches gi.srs.gLagrange gi.vk.domain.getOmega)
    (m : ConstraintSystemMeta) :
    generateBaseVkPrefix (P := P) (single (buildInputsOf gi m) a.baseSum) =
      generateBaseVkPrefix (P := P) (buildInputsOf gi m) := by
  have hv : decideBool (P.decEqG₁ (1 * a.baseSum) P.g₁) =
      decideBool (P.decEqG₁ (gi.srs.gLagrange.foldl (· * ·) 1) P.g₁) := by
    rw [one_mul,h.base]
  simp only [generateBaseVkPrefix,single,buildInputsOf,List.foldl_cons,List.foldl_nil,hv]
  rfl

omit [DecidableEq G₂] in
theorem encodings_eq (h : a.Matches gi.srs.gLagrange gi.vk.domain.getOmega)
    (m : ConstraintSystemMeta) :
    generateBaseVkEncodings (P := P) gi.codecs (single (buildInputsOf gi m) a.tauSum) =
      generateBaseVkEncodings (P := P) gi.codecs (buildInputsOf gi m) := by
  have hv : srsTauIsConsistent (P := P) [a.tauSum] gi.vk.domain.getOmega gi.srs.sG2 =
      srsTauIsConsistent (P := P) gi.srs.gLagrange gi.vk.domain.getOmega gi.srs.sG2 := by
    rw [srsTauIsConsistent,srsTauIsConsistent,tau_single,h.tau]
  simp only [generateBaseVkEncodings,single,buildInputsOf,hv]
  rfl

omit [DecidableEq G₂] in
theorem body_eq (h : a.Matches gi.srs.gLagrange gi.vk.domain.getOmega)
    (m : ConstraintSystemMeta) (pre : Preamble) :
    generateBaseVkBody (P := P) gi.codecs (single (buildInputsOf gi m) a.tauSum) pre =
      generateBaseVkBody (P := P) gi.codecs (buildInputsOf gi m) pre := by
  unfold generateBaseVkBody
  rw [encodings_eq h]
  rfl

theorem baseKey_eq (h : a.Matches gi.srs.gLagrange gi.vk.domain.getOmega)
    (m : ConstraintSystemMeta) :
    baseKey gi a m = generateBaseVk gi.codecs (buildInputsOf gi m) := by
  unfold baseKey
  simp only [prefix_eq h,body_eq h]
  rfl

def stamp (gi : GenInput r G₁ G₂ Gₜ) (a : Sums G₁) (m : ConstraintSystemMeta) :
    Except Fault H256 := do
  return keccak256 (← srsFingerprintPreimage gi.codecs (buildInputsOf gi m) a.tauSum)

omit [DecidableEq G₂] in
theorem stamp_eq (h : a.Matches gi.srs.gLagrange gi.vk.domain.getOmega)
    (m : ConstraintSystemMeta) :
    stamp gi a m = srsFingerprint gi.codecs (buildInputsOf gi m) := by
  rw [stamp,srsFingerprint,← h.tau]
  rfl

#assert_axioms prefix_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms encodings_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms body_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms baseKey_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms stamp_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compact

