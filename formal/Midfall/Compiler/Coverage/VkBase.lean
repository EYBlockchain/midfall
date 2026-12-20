import Midfall.Compiler.Coverage.VkConstants
import Midfall.Compiler.Coverage.VkLayout
import Midfall.Compiler.Coverage.VkFingerprint

/-! Total base key, with each header word and each commitment identified. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkBaseG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkBaseG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk

variable {i : Inputs} {gi : DeciderRequest.Model} {m : ConstraintSystemMeta}
  {x : Release.Pinned.Request} {q : DeciderRequest.Input}
  {t : Decider.Target} {c : Codegen.Target}

def base (i : Inputs) : Halo2VerifyingKey :=
  { constructorPayloadMptr := vkConstructorPayloadStart
    constants := header i
    fixedComms := i.vk.fixedCommitments.toList.map encodeG1
    permutationComms := i.vk.permutation.commitments.toList.map encodeG1
    quotientConstOffsetWords := none
    quotientConstWords := 0
    quotientProgramOffsetWords := none
    quotientProgramWords := 0
    quotientConstLabels := []
    quotientConstHeaders := [] }

theorem base_ok (h : Valid i) :
    generateBaseVk (P := pairingC) Release.Pinned.codecs i = .ok (base i) := by
  have he := entries i (scalarWords i) (a := words (encodeG1 g1zGen)) rfl
    (size_g2 i.params.g2) (size_g2 i.params.sG2⁻¹)
  simp only [generateBaseVk,scalars h,generateBaseVkBody,points h,commitments]
  simp only [bind,Except.bind,constructor_valid]
  erw [he]
  rfl

/-- Identifies the shared prefix, constructor pointer and commitment payload
of any stage. The constants and packed program may extend the header. -/
structure Shape (i : Inputs) (v : Halo2VerifyingKey) : Prop where
  mptr : v.constructorPayloadMptr = vkConstructorPayloadStart
  fixed : v.fixedComms = i.vk.fixedCommitments.toList.map encodeG1
  perm : v.permutationComms = i.vk.permutation.commitments.toList.map encodeG1
  headerEq : v.constants.take 31 = header i

variable {v : Halo2VerifyingKey} {c p : Nat}

theorem base_shape (i : Inputs) : Shape i (base i) :=
  ⟨rfl,rfl,rfl,List.take_of_length_le (header_length i).le⟩

theorem Shape.fixed_length (h : Shape i v) :
    v.fixedComms.length = i.vk.fixedCommitments.size := by simp [h.fixed]

theorem Shape.perm_length (h : Shape i v) :
    v.permutationComms.length = i.vk.permutation.commitments.size := by simp [h.perm]

theorem Shape.size (h : Shape i v) (hs : Sections v 31 c p) :
    v.len = (31+c+p)*32 +
      (i.vk.fixedCommitments.size + i.vk.permutation.commitments.size)*128 := by
  rw [hs.size,h.fixed_length,h.perm_length]

theorem base_size (i : Inputs) : (base i).len = 31*32 +
    (i.vk.fixedCommitments.size + i.vk.permutation.commitments.size)*128 := by
  rw [Halo2VerifyingKey.len,(base_shape i).fixed_length,(base_shape i).perm_length]
  change (header i).length * 32 + _ = _
  rw [header_length]


theorem Shape.bounds (h : Shape i v) (hc : Circuit i.vk i.numInstances) :
    v.fixedComms.length ≤ 128 ∧ v.permutationComms.length ≤ 64 := by
  obtain ⟨_,hd⟩ := hc.bounded
  rw [h.fixed_length,h.perm_length,hc.domain.wf.fixedCommitmentsMatch,
    hc.domain.wf.permutationCommitmentsMatch]
  exact ⟨hd.fixed,hd.permutation⟩

theorem Shape.length_bounds (h : Shape i v) (hs : Sections v 31 c p)
    (hc : Circuit i.vk i.numInstances) :
    (31+c+p)*32 ≤ v.len ∧ v.len ≤ 25568 + (c+p)*32 := by
  obtain ⟨hf,hp⟩ := h.bounds hc
  rw [hs.size]
  omega

end Vk

#assert_axioms Vk.Shape.bounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Shape.length_bounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.base_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.base_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Shape.fixed_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Shape.perm_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Shape.size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.base_size [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

