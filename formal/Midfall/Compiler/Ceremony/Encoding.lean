import Midfall.Compiler.Ceremony.Format

/-! Public specialization of the two G2 reads in the generator.
The setup fingerprint uses the positive point and the verification
header uses its inverse. Existing G1 encoders and word splitting are
shared unchanged. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Ceremony

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul (blsR)
open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.CheckedGenerator.Release

namespace Input

variable {q : Input} {s : G2fold}

/-- Convert EIP coordinates into the 48-byte little-endian limbs
consumed by the existing VK generator. -/
def reprG2 (bs : Bytes) : G2AffineRepr :=
  let limb (n : Nat) := bytesToNats
    (natToBytesLE (bytesToNatBE (bs.extract (n*64) ((n+1)*64))) 48)
  if bs = g2foldToEip 1 then ⟨none,true⟩
  else ⟨some ((limb 0,limb 1),(limb 2,limb 3)),false⟩

theorem repr_point (s : G2fold) :
    reprG2 (g2foldToEip s) = Pinned.codecs.g2Repr s := by
  unfold reprG2 Pinned.codecs
  simp only [beq_iff_eq]
  by_cases h : s = 1
  · rw [ite_eq_left (congrArg g2foldToEip h),ite_eq_left h]
  · rw [ite_eq_right (mt g2foldToEip_injective.eq_iff.mp h),ite_eq_right h]
    rfl

def encodings (q : Input) :
    Except Fault (List Word256 × List Word256 × List Word256) := do
  let a ← g1ToU256s (Pinned.codecs.g1Repr g1zGen)
  let b ← g2ToU256s (Pinned.codecs.g2Repr (g2foldExp 1))
  let c ← g2ToU256s (reprG2 q.point.neg)
  return (a,b,c)

theorem encodings_eq (hτ : q.Attested) (hs : q.Represents s) (m : ConstraintSystemMeta) :
    q.encodings = generateBaseVkEncodings (p := r) (P := pairingC)
      (q.model s).codecs (buildInputsOf (q.model s) m) := by
  have ht := (attested_iff hs).mp hτ
  unfold encodings generateBaseVkEncodings
  dsimp only [buildInputsOf,model,context]
  rw [Point.neg_eq hs,repr_point]
  erw [ite_eq_left ht]
  rfl

private def extend (start : Bytes) (words : List Word256) : Bytes :=
  words.foldl (fun acc word => acc.append (wordToBytesBE word)) start

def fingerprintPreimage (q : Input) (τ : G₁z) : Except Fault Bytes := do
  let tag := asciiBytes "halo2-solidity-verifier-srs-v1"
  let start := tag.append (natToBytesBE q.basis.length 8)
  let gen ← g2ToU256s (Pinned.codecs.g2Repr (g2foldExp 1))
  let pt ← g2ToU256s (reprG2 q.point.bytes)
  let g1 ← g1ToU256s (Pinned.codecs.g1Repr τ)
  return extend (extend (extend start gen) pt) g1

theorem fingerprintPreimage_eq (hs : q.Represents s) (m : ConstraintSystemMeta) (τ : G₁z) :
    q.fingerprintPreimage τ = srsFingerprintPreimage
      (q.model s).codecs (buildInputsOf (q.model s) m) τ := by
  unfold fingerprintPreimage
  rw [show q.point.bytes = g2foldToEip s from hs,repr_point]
  rfl

def fingerprint (q : Input) : Except Fault Word256 := do
  let τ := srsTauCommitment q.basis q.key.domain.getOmega
  return keccak256 (← q.fingerprintPreimage τ)

theorem fingerprint_eq (hs : q.Represents s) (m : ConstraintSystemMeta) :
    q.fingerprint = srsFingerprint (q.model s).codecs (buildInputsOf (q.model s) m) := by
  unfold fingerprint
  dsimp only
  rw [fingerprintPreimage_eq hs m]
  rfl

end Input

#assert_axioms Input.repr_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.encodings_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.fingerprintPreimage_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.fingerprint_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Ceremony

