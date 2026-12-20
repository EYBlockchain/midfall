import Midfall.Compiler.Coverage.VkCodec

/-! Success of every header write, including the three padded group
encodings and all accumulator words. Header values remain symbolic. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkHeaderG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkHeaderG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


abbrev Inputs := VerifierBuildInputs r G₁z G2fold
abbrev Scalars := Word256 × Word256 × Word256 × Word256 × Word256
abbrev Constants := List (String × Word256)

structure Valid (i : Inputs) : Prop where
  domain : Domain i.vk
  setup : Setup i.vk i.params.gLagrange i.params.sG2
  generator : i.params.g2 = g2foldExp 1

variable {i : Inputs} {gi : DeciderRequest.Model} {m : ConstraintSystemMeta}
  {x : Release.Pinned.Request} {q : DeciderRequest.Input}
  {t : Decider.Target} {c : Codegen.Target}

def scalarWords (i : Inputs) : Scalars :=
  let d := i.vk.domain
  (frWord i.vk.transcriptRepr,frWord (((2^d.k : Nat) : Fr r)⁻¹),
    frWord d.getOmega,frWord d.getOmegaInv,frWord (powVartime d.getOmegaInv i.meta_.rotationLast.natAbs))

def constants (i : Inputs) (pre : Scalars) (a b d : List Word256) : Constants :=
  [("vk_digest",pre.1),
   ("num_instances",BitVec.ofNat 256 i.numInstances),
   ("k",BitVec.ofNat 256 i.vk.domain.k),
   ("n_inv",pre.2.1),("omega",pre.2.2.1),("omega_inv",pre.2.2.2.1),
   ("omega_inv_to_l",pre.2.2.2.2),
   ("has_accumulator",BitVec.ofNat 256 (if i.accEncoding.isSome then 1 else 0)),
   ("acc_offset",match i.accEncoding with | some e => BitVec.ofNat 256 e.offset | none => 0),
   ("num_acc_limbs",match i.accEncoding with | some e => BitVec.ofNat 256 e.numLimbs | none => 0),
   ("num_acc_limb_bits",match i.accEncoding with | some e => BitVec.ofNat 256 e.numLimbBits | none => 0)]
  ++ ["g1_x_hi","g1_x_lo","g1_y_hi","g1_y_lo"].zip a
  ++ ["g2_x_c0_hi","g2_x_c0_lo","g2_x_c1_hi","g2_x_c1_lo",
      "g2_y_c0_hi","g2_y_c0_lo","g2_y_c1_hi","g2_y_c1_lo"].zip b
  ++ ["neg_s_g2_x_c0_hi","neg_s_g2_x_c0_lo","neg_s_g2_x_c1_hi","neg_s_g2_x_c1_lo",
      "neg_s_g2_y_c0_hi","neg_s_g2_y_c0_lo","neg_s_g2_y_c1_hi","neg_s_g2_y_c1_lo"].zip d

def header (i : Inputs) : Constants :=
  constants i (scalarWords i) (words (encodeG1 g1zGen)) (encodeG2 i.params.g2) (encodeG2 i.params.sG2⁻¹)

theorem header_length (i : Inputs) : (header i).length = 31 := by
  simp only [header,constants,List.length_append,List.length_zip,size_g2]
  rfl

theorem scalars (h : Valid i) :
    generateBaseVkPrefix (P := pairingC) i = .ok (scalarWords i) := by
  have hg : decideBool (pairingC.decEqG₁ (i.params.gLagrange.foldl (· * ·) 1) pairingC.g₁) = true :=
    (decideBool_eq_true_iff _).mpr h.setup.sum
  have h₂ : (i.params.g2 == pairingC.g₂) = true := beq_iff_eq.mpr h.generator
  simp only [generateBaseVkPrefix,feToU256_frToRepr,invert,bind,Except.bind,hg,h₂,ite_true]
  erw [ite_eq_right h.domain.nz]
  rfl

theorem points (h : Valid i) :
    generateBaseVkEncodings (P := pairingC) Release.Pinned.codecs i =
      .ok (words (encodeG1 g1zGen),encodeG2 i.params.g2,encodeG2 i.params.sG2⁻¹) := by
  unfold generateBaseVkEncodings
  dsimp only
  erw [ite_eq_left h.setup.consistent]
  simp only [g1,g2,bind,Except.bind]
  rfl


end Vk

#assert_axioms Vk.header_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.scalars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.points [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

