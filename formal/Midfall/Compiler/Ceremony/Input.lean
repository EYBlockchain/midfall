import Midfall.Compiler.Ceremony.Point
import Midfall.Compiler.Request.Key

/-! Public-point profile for a separately attested ceremony setup. Its
file format never accepts an exponent in place of the G2 coordinates.
The mathematical interpretation quantifies over the unique group
element represented by the public frame. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Ceremony

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.CheckedGenerator.Release
open Request (Codec Octets unpack pack)

/-- Canonical EIP bytes for a G2 point with executable curve and subgroup validation. -/
structure Point where
  raw : AffinePt (Nat × Nat)
  checked : readG2 (g2PointBytes raw) = some raw

namespace Point

def bytes (p : Point) : Bytes := g2PointBytes p.raw

def neg (p : Point) : Bytes := g2PointBytes (affineNeg fp2Ops p.raw)

def parse (bs : Bytes) : Option Point :=
  match h : readG2 bs with
  | none => none
  | some p => some ⟨p,by rw [(readG2_iff.mp h).2.2.1]; exact h⟩

theorem parse_bytes (p : Point) : parse p.bytes = some p := by
  unfold parse bytes
  split
  · rename_i h
    rw [p.checked] at h
    contradiction
  · rename_i a ha
    rw [p.checked] at ha
    cases ha
    rfl

theorem parse_iff {bs : Bytes} {p : Point} : parse bs = some p ↔ p.bytes = bs := by
  constructor
  · intro h
    unfold parse at h
    split at h
    · contradiction
    · rename_i a ha
      cases h
      exact (readG2_iff.mp ha).2.2.1
  · rintro rfl
    exact parse_bytes p

theorem neg_eq {p : Point} {s : G2fold} (hs : p.bytes = g2foldToEip s) :
    p.neg = g2foldToEip s⁻¹ := by
  have h : negative p.bytes = some p.neg := by
    simp only [negative,bytes,p.checked,Option.map_some]
    rfl
  rw [hs,negative_point] at h
  exact (Option.some.inj h).symm

def codec : Codec Point :=
  Codec.fixed 256 bytes parse (fun p => g2PointBytes_size p.raw) parse_bytes

end Point

/-- All compiler inputs are public. No component carries a scalar
representation of the second G2 point. -/
structure Input where
  key : VerifyingKey (Fr r) G₁z
  basis : List G₁z
  point : Point
  instances : Nat
  tag : Option Word256 := none

namespace Input

/-- Common inputs to stages independent of the second G2 point. These
stages are proved invariant under replacement of the identity field. -/
def context (q : Input) : GenInput r G₁z G2fold G₁z :=
  { E := Pinned.env, encG2 := g2foldToEip, vk := q.key
    srs := { gLagrange := q.basis, g2 := g2foldExp 1, sG2 := 1 }
    codecs := Pinned.codecs, cfg := GeneratorConfig.new q.instances 1
    flags := { separate := true, trace := false, gasCheckpoints := false
               externalQuotient := false, expectedQuotient := none, provenance := q.tag }
    features := "truncated-challenges", frDelta := hashHex Pinned.delta.val }

/-- Mathematical interpretation only. No executable public compiler
operation takes the representative `s` as an argument. -/
def model (q : Input) (s : G2fold) : GenInput r G₁z G2fold G₁z :=
  { q.context with srs := { q.context.srs with sG2 := s } }

theorem laws (q : Input) (s : G2fold) : Release.BackendLaws (q.model s) Backend.product Backend.gas :=
  ⟨Backend.holds,Backend.codec,Backend.functional⟩

def Represents (q : Input) (s : G2fold) : Prop := q.point.bytes = g2foldToEip s

theorem unique {q : Input} {s t : G2fold} (hs : q.Represents s) (ht : q.Represents t) :
    s = t := g2foldToEip_injective (hs.symm.trans ht)

/-- The oracle is given exactly two EIP pairs. The G1 generator is
negated so the input's positive G2 frame is passed verbatim. -/
def frame (q : Input) : Bytes :=
  let τ := srsTauCommitment q.basis q.key.domain.getOmega
  pairingFrame [(g1CodecC.toEip τ,g2foldToEip (g2foldExp 1)),
                (g1CodecC.toEip g1zGen⁻¹,q.point.bytes)]

/-- Public setup attestation. This is a predicate on a single EIP frame.
It is independent of all compiler output. -/
def Attested (q : Input) : Prop := Backend.product q.frame = true

end Input

#assert_axioms Point.parse_iff [propext, Quot.sound] native []
#assert_axioms Point.neg_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Point.codec [propext, Quot.sound] native []
#assert_axioms Input.laws [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.unique [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Ceremony

