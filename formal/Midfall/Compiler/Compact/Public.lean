import Midfall.Compiler.Compact.Sums
import Midfall.Compiler.Ceremony.Encoding

/-! The public-setup route takes a real Lagrange basis and encoded G2
point, with the decider configuration and flags. It exposes the exact
two-pair public attestation frame. No executable step consumes the
exponent of a ceremony point. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Compact

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2
open Midfall.CheckedGenerator.Release

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

structure Public where
  key : VerifyingKey FrR G₁z
  basis : List G₁z
  point : Ceremony.Point
  cfg : GeneratorConfig
  flags : RenderFlags

namespace Public

def ceremony (q : Public) : Ceremony.Input :=
  ⟨q.key,q.basis,q.point,q.cfg.numInstances,q.flags.provenance⟩

def context (q : Public) : GenInput r G₁z G2fold G₁z :=
  {q.ceremony.context with cfg := q.cfg, flags := q.flags}

/-- Only the semantic theorem quantifies over this mathematical representative. -/
noncomputable def model (q : Public) (s : G2fold) : GenInput r G₁z G2fold G₁z :=
  {q.ceremony.model s with cfg := q.cfg, flags := q.flags}

def sums (q : Public) := summarize q.basis q.key.domain.getOmega

def frame (q : Public) (a : Sums G₁z) : Bytes :=
  pairingFrame [(g1CodecC.toEip a.tauSum,g2foldToEip (g2foldExp 1)),
                (g1CodecC.toEip g1zGen⁻¹,q.point.bytes)]

def attestation (q : Public) := q.frame q.sums

abbrev Represents (q : Public) (s : G2fold) := q.ceremony.Represents s
abbrev Attested (q : Public) := q.ceremony.Attested
abbrev Matches (q : Public) (a : Sums G₁z) := a.Matches q.basis q.key.domain.getOmega

variable {q : Public} {a : Sums G₁z} {s : G2fold}

theorem sums_ok (q : Public) : q.Matches q.sums := summarize_ok _ _

theorem frame_eq (h : q.Matches a) : q.frame a = q.ceremony.frame := by
  rw [frame,← h.tau]
  rfl

theorem frame_size (q : Public) : q.attestation.size = 768 := by
  rw [attestation,frame_eq q.sums_ok]
  exact q.ceremony.frame_size

theorem attested_iff (q : Public) : Backend.product q.attestation = true ↔ q.Attested := by
  rw [attestation,frame_eq q.sums_ok]
  rfl

theorem represent (h : q.Attested) :
    ∃! s, q.Represents s ∧
      srsTauIsConsistent (P := pairingC) q.basis q.key.domain.getOmega s = true :=
  Ceremony.Input.attestation h

theorem laws (q : Public) (s : G2fold) :
    Release.BackendLaws (q.model s) Backend.product Backend.gas :=
  ⟨Backend.holds,Backend.codec,Backend.functional⟩

end Public

#assert_axioms Public.sums_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.frame_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.frame_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.attested_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.represent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.laws [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compact

