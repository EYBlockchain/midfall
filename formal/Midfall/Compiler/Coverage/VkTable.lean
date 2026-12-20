import Midfall.Compiler.Coverage.VkFill

/-! Exact QVM layout states before and after materialization. A larger reservation is permitted than the candidate actually uses. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkTableG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkTableG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


abbrev Counts := Nat × Nat

def needed (b : VkQuotientBuild) : Counts :=
  (b.consts.length,PackedProgramCodec.wordLenForBytes b.bytes.size)

def zeroed (i : Inputs) (n : Counts) : Halo2VerifyingKey :=
  { base i with
    constants := header i ++ List.replicate n.1 ("quotient_const",0) ++
      List.replicate n.2 ("quotient_program",0) }

def written (i : Inputs) (n : Counts) (b : VkQuotientBuild) : Halo2VerifyingKey :=
  { base i with
    constants := header i ++ padded "quotient_const" n.1 b.consts ++
      padded "quotient_program" n.2 (PackedProgramCodec.encodeWords b.bytes) }

def qvm (i : Inputs) (n : Counts) (b : VkQuotientBuild) : Halo2VerifyingKey :=
  { written i n b with
    quotientConstOffsetWords := some 31
    quotientConstWords := n.1
    quotientProgramOffsetWords := some (31+n.1)
    quotientProgramWords := n.2 }

def ready (i : Inputs) (n : Counts) (b : VkQuotientBuild) : VkReservationState :=
  ⟨zeroed i n,n.1,n.2,some b⟩

def checked (n : Counts) (b : VkQuotientBuild) : VkLayoutChecked :=
  ⟨b,31,31+n.1,PackedProgramCodec.encodeWords b.bytes⟩

variable {i : Inputs} {n : Counts} {b : VkQuotientBuild} {P : Type} {env : VkBuildEnv P}

theorem zeroed_empty (i : Inputs) : zeroed i (0,0) = base i := by
  simp [zeroed,base]

theorem zeroed_length (i : Inputs) (n : Counts) :
    (zeroed i n).constants.length = 31+n.1+n.2 := by simp [zeroed,header_length,Nat.add_assoc]

theorem zeroed_shape (i : Inputs) (n : Counts) : Shape i (zeroed i n) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  simp only [zeroed,List.append_assoc,List.take_left' (header_length i)]

theorem zeroed_size (i : Inputs) (n : Counts) :
    (zeroed i n).len = (31+n.1+n.2)*32 +
      ((zeroed i n).fixedComms.length + (zeroed i n).permutationComms.length)*128 := by
  rw [Halo2VerifyingKey.len,zeroed_length]

theorem fits_packed (h : needed b ≤ n) :
    (PackedProgramCodec.encodeWords b.bytes).length ≤ n.2 := by
  rw [packed_length]
  exact h.2

theorem qvm_shape (i : Inputs) (n : Counts) (b : VkQuotientBuild) : Shape i (qvm i n b) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  simp only [qvm,written,List.append_assoc,List.take_left' (header_length i)]

theorem qvm_sections (i : Inputs) (h : needed b ≤ n) :
    Sections (qvm i n b) 31 n.1 n.2 := by
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl⟩
  simp only [qvm,written,List.length_append,header_length,
    padded_length (ws := b.consts) _ h.1,padded_length _ (fits_packed h)]

theorem zeroed_equal_written (i : Inputs) (h : needed b ≤ n) :
    EqualSize (zeroed i n) (written i n b) :=
  ⟨(zeroed_length i n).trans (qvm_sections i h).count.symm,rfl,rfl⟩

theorem zeroed_equal_qvm (i : Inputs) (h : needed b ≤ n) :
    EqualSize (zeroed i n) (qvm i n b) :=
  ⟨(zeroed_length i n).trans (qvm_sections i h).count.symm,rfl,rfl⟩

theorem checked_ok (h : needed b ≤ n) :
    generateVkLayoutChecks Features.solidity env i 31 (ready i n b) =
      .ok (checked n b) := by
  have hc : b.consts.length ≤ n.1 := h.1
  have hs := (payload_size 31 n.1 n.2 _ _).trans (zeroed_size i n).symm
  simp only [generateVkLayoutChecks,ready,forVk,unwrapAt,const_offset,program_offset,
    const_length,program_length,beq_self_eq_true,hs,hc,fits_packed h,bind,Except.bind]
  rfl

theorem written_ok (i : Inputs) (h : needed b ≤ n) :
    (do
      let v ← b.consts.zipIdx.foldlM (fillConstStep 31) (zeroed i n)
      (PackedProgramCodec.encodeWords b.bytes).zipIdx.foldlM (fillProgramStep (31+n.1)) v) =
      .ok (written i n b) := by
  have hc : b.consts.length ≤ n.1 := h.1
  have hl : (header i ++ padded "quotient_const" n.1 b.consts).length = 31+n.1 := by
    rw [List.length_append,header_length,padded_length _ hc]
  unfold zeroed
  rw [fill_consts _ _ _ _ _ _ (header_length i) hc]
  exact fill_program _ (base i) _ _ _ hl (fits_packed h)


end Vk

#assert_axioms Vk.zeroed_empty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.zeroed_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.zeroed_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.zeroed_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.fits_packed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.qvm_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.qvm_sections [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.zeroed_equal_written [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.zeroed_equal_qvm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.checked_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.written_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

