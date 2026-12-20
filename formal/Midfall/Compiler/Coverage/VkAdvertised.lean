import Midfall.Compiler.Coverage.VkDirect

/-! Key and SRS generation for either request family. The statements apply to any raw metadata and Direct table. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkAdvG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkAdvG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

variable {gi : DeciderRequest.Model} {m : ConstraintSystemMeta}
  {x : Release.Pinned.Request} {q : DeciderRequest.Input}
  {t : Decider.Target} {c : Codegen.Target}

theorem Vk.codecs (hd : q.Denotes t gi) : gi.codecs = Release.Pinned.codecs := by
  unfold DeciderRequest.Input.Denotes at hd
  split at hd
  · subst gi
    rfl
  · obtain ⟨_,_,rfl⟩ := hd
    rfl

theorem Advertised.vkCircuit (h : Advertised t q) (hd : q.Denotes t gi) (m : ConstraintSystemMeta) :
    Circuit (buildInputsOf gi m).vk (buildInputsOf gi m).numInstances := by
  change Circuit gi.vk gi.cfg.numInstances
  rw [hd.fields.1,hd.fields.2.1]
  exact h.circuit

theorem Advertised.vkValid (h : Advertised t q) (hd : q.Denotes t gi) (m : ConstraintSystemMeta) :
    Vk.Valid (buildInputsOf gi m) := by
  obtain ⟨gj,⟨hj,hc,hf⟩,_⟩ := h.model
  cases hd.unique hj
  exact ⟨(h.vkCircuit hd m).domain,⟨hf,hc.sum,hc.pairing⟩,hc.generator⟩

theorem BaseAdvertised.vkValid (h : BaseAdvertised c x) (m : ConstraintSystemMeta) :
    Vk.Valid (buildInputsOf x.input m) := ⟨h.circuit.domain,h.setup,rfl⟩

theorem Advertised.vkBase (h : Advertised t q) (hd : q.Denotes t gi) (m : ConstraintSystemMeta) :
    generateBaseVk (P := pairingC) gi.codecs (buildInputsOf gi m) =
      .ok (Vk.base (buildInputsOf gi m)) := by
  rw [Vk.codecs hd]
  exact Vk.base_ok (h.vkValid hd m)

theorem BaseAdvertised.vkBase (h : BaseAdvertised c x) (m : ConstraintSystemMeta) :
    generateBaseVk (P := pairingC) x.input.codecs (buildInputsOf x.input m) =
      .ok (Vk.base (buildInputsOf x.input m)) := Vk.base_ok (h.vkValid m)

theorem Advertised.vkDirect (h : Advertised t q) (hd : q.Denotes t gi) (m : ConstraintSystemMeta)
    (ts : List VkTableWord) :
    generateVkDirect (P := pairingC) gi.codecs (buildInputsOf gi m) ts =
      .ok (Vk.direct (buildInputsOf gi m) ts) := by
  rw [Vk.codecs hd]
  exact Vk.direct_ok (h.vkValid hd m) ts

theorem BaseAdvertised.vkDirect (h : BaseAdvertised c x) (m : ConstraintSystemMeta)
    (ts : List VkTableWord) :
    generateVkDirect (P := pairingC) x.input.codecs (buildInputsOf x.input m) ts =
      .ok (Vk.direct (buildInputsOf x.input m) ts) := Vk.direct_ok (h.vkValid m) ts

theorem Advertised.fingerprint (_h : Advertised t q) (hd : q.Denotes t gi) (m : ConstraintSystemMeta) :
    srsFingerprint gi.codecs (buildInputsOf gi m) = .ok (Vk.fingerprint (buildInputsOf gi m)) := by
  rw [Vk.codecs hd]
  exact Vk.fingerprint_ok _

theorem BaseAdvertised.fingerprint (_h : BaseAdvertised c x) (m : ConstraintSystemMeta) :
    srsFingerprint x.input.codecs (buildInputsOf x.input m) =
      .ok (Vk.fingerprint (buildInputsOf x.input m)) := Vk.fingerprint_ok _


#assert_axioms Vk.codecs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Advertised.vkCircuit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Advertised.vkValid [propext, Classical.choice, Quot.sound] native []
#assert_axioms BaseAdvertised.vkValid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Advertised.vkBase [propext, Classical.choice, Quot.sound] native []
#assert_axioms BaseAdvertised.vkBase [propext, Classical.choice, Quot.sound] native []
#assert_axioms Advertised.vkDirect [propext, Classical.choice, Quot.sound] native []
#assert_axioms BaseAdvertised.vkDirect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Advertised.fingerprint [propext, Classical.choice, Quot.sound] native []
#assert_axioms BaseAdvertised.fingerprint [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

