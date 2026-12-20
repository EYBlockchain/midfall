import Midfall.Compiler.Coverage.VkCodec

/-! Totality of the five-section layout and constructor memory checks,
independent of every concrete commitment or quotient word. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkLayoutG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkLayoutG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


def payload (h c p f s : Nat) : VkPayloadLayout :=
  ⟨[⟨.header,0,h⟩,⟨.quotientConstants,h,c⟩,⟨.quotientProgram,h+c,p⟩,
    ⟨.fixedCommitments,h+c+p,f*4⟩,⟨.permutationCommitments,h+c+p+f*4,s*4⟩],
    h+c+p+f*4+s*4⟩

theorem payload_valid (h c p f s : Nat) : (payload h c p f s).validate = .ok () := by
  simp [VkPayloadLayout.validate,VkPayloadLayout.validate.validateSections,
    payload,PayloadSection.wordEnd,bind,Except.bind,pure,Except.pure]

theorem forVk (h c p f s : Nat) :
    VkPayloadLayout.forVk h c p f s = .ok (payload h c p f s) := by
  let a : VkPayloadLayout :=
    ⟨[⟨.header,0,h⟩,⟨.quotientConstants,0+h,c⟩,⟨.quotientProgram,0+h+c,p⟩,
      ⟨.fixedCommitments,0+h+c+p,f*4⟩,⟨.permutationCommitments,0+h+c+p+f*4,s*4⟩],
      0+h+c+p+f*4+s*4⟩
  have eq : a = payload h c p f s := by simp [a,payload]
  change (a.validate >>= fun _ => Except.ok a) = _
  rw [eq,payload_valid]
  rfl

theorem const_offset (h c p f s : Nat) :
    (payload h c p f s).wordOffset .quotientConstants = .ok h := rfl
theorem program_offset (h c p f s : Nat) :
    (payload h c p f s).wordOffset .quotientProgram = .ok (h+c) := rfl
theorem const_length (h c p f s : Nat) :
    (payload h c p f s).wordLen .quotientConstants = .ok c := rfl
theorem program_length (h c p f s : Nat) :
    (payload h c p f s).wordLen .quotientProgram = .ok p := rfl

theorem payload_size (h c p f s : Nat) :
    (payload h c p f s).totalBytes = (h+c+p)*32 + (f+s)*128 := by
  change (h+c+p+f*4+s*4)*32 = _
  omega

theorem constructor_valid (len : Nat) :
    (VkConstructorMemoryLayout.new len).validate = .ok () := by
  have fit : alignUp len Generator.wordBytes % Generator.wordBytes = 0 := by
    unfold alignUp
    exact Nat.mul_mod_left _ _
  have start : vkConstructorPayloadStart % Generator.wordBytes = 0 := rfl
  have safe : ¬ vkConstructorPayloadStart < solidityReservedMemoryBytes := by decide
  simp [VkConstructorMemoryLayout.new,VkConstructorMemoryLayout.validate,MemoryArena.allocPhaseScratch,
    MemoryArena.allocFixed,MemoryArena.intoMap,memoryArenaDefault,MemoryMap.push,memoryMapDefault,
    MemoryMap.validate,memoryMapValidateReserved,memoryMapValidatePairs,memoryMapValidateAgainst,
    memoryRegionNew,fit,start,safe,bind,Except.bind,pure,Except.pure]

variable {v : Halo2VerifyingKey} {h c p : Nat}

structure Sections (v : Halo2VerifyingKey) (h c p : Nat) : Prop where
  mptr : v.constructorPayloadMptr = vkConstructorPayloadStart
  count : v.constants.length = h+c+p
  constants : v.quotientConstWords = c
  program : v.quotientProgramWords = p
  constOffset : v.quotientConstOffsetWords = some h
  programOffset : v.quotientProgramOffsetWords = some (h+c)

theorem Sections.layout (w : Sections v h c p) : v.payloadLayout =
    .ok (payload h c p v.fixedComms.length v.permutationComms.length) := by
  have hl : c+p ≤ h+c+p := by omega
  have hs : h+c+p-(c+p) = h := by omega
  simp [Halo2VerifyingKey.payloadLayout,w.count,w.constants,w.program,hl,hs,
    w.constOffset,w.programOffset,forVk,const_offset,program_offset,
    bind,Except.bind,pure,Except.pure]

theorem Sections.size (w : Sections v h c p) : v.len =
    (h+c+p)*32 + (v.fixedComms.length + v.permutationComms.length)*128 := by
  rw [Halo2VerifyingKey.len,w.count]

theorem Sections.validate (w : Sections v h c p) : v.validatePayloadLayout = .ok () := by
  have he : (VkConstructorMemoryLayout.new v.runtimeLen).payloadMptr = vkConstructorPayloadStart := rfl
  simp [Halo2VerifyingKey.validatePayloadLayout,w.layout,payload_size,w.size,constructor_valid,
    w.mptr,he,bind,Except.bind,pure,Except.pure]

end Vk

#assert_axioms Vk.payload_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.forVk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.const_offset [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.program_offset [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.const_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.program_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.payload_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.constructor_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Sections.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Sections.size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Sections.validate [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

