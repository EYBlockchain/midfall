import Midfall.Compiler.Backend.Codec
import Midfall.Yul.Bridge

/-!
A concrete model for all backend hypotheses used by the checked
Solidity release theorem. G₁z is the generated subgroup of the curve.
G2fold stores a scalar and encodes its multiple of the G2 generator.
The target group is G₁z, with e(P,k) given by scalar multiplication.

This witnesses consistency of the algebra and byte interfaces.
Its product is a mathematical function. Decoding G2fold from a
point uses choice. A Miller loop implementation lies outside this model.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.LoweringV3
open YulSemantics.EVM

/-- The two-pair operation on raw bytes, using the very G1 decoder
of the executable verifier and the inverse of the G2 exponent encoding. -/
noncomputable def product : PairingProduct :=
  pairingProductOf (P := pairingC) g1CodecC g2foldOfEip?

/-- One total remaining-gas oracle for the unmetered execution model.
The value is fixed to the maximum word. -/
def gas : ExternalGas := .ofFun fun _ => -1

theorem functional : gas.Functional := Bridge.ofFun_functional _

theorem available (s : EvmState) : gas.Gas s (-1) := rfl

theorem holds : Eip2537.Holds (P := pairingC) g1CodecC ⟨g2foldToEip⟩ product := by
  have hf : FrameLaws g1CodecC g2CodecFold g2foldOfEip? :=
    ⟨codec.ofEip_toEip, codec.eipWidth, frameLaws_g2fold.g2_ofEip, frameLaws_g2fold.g2_width⟩
  obtain ⟨_,h⟩ := holds_exhibited_C
  exact ⟨h.g1Valid, h.g2Valid, pairingProductOf_pairing2 g1CodecC g2CodecFold g2foldOfEip? hf,
    h.g1Add, h.g1Msm1, h.g1Decodes⟩

theorem laws : ∃ p : PairingProduct,
    Eip2537.Holds (P := pairingC) g1CodecC ⟨g2foldToEip⟩ p ∧ G1CodecLawsV3 g1CodecC :=
  ⟨product, holds, codec⟩

theorem model : ∃ (p : PairingProduct) (g : ExternalGas),
    Eip2537.Holds (P := pairingC) g1CodecC ⟨g2foldToEip⟩ p ∧ G1CodecLawsV3 g1CodecC ∧
    g.Functional ∧ ∀ s, ∃ n, g.Gas s n :=
  ⟨product, gas, holds, codec, functional, fun s => ⟨_,available s⟩⟩

#assert_axioms functional [propext, Classical.choice, Quot.sound] native []
#assert_axioms available [propext, Classical.choice, Quot.sound] native []
#assert_axioms holds [propext, Classical.choice, Quot.sound] native []
#assert_axioms laws [propext, Classical.choice, Quot.sound] native []
#assert_axioms model [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend
