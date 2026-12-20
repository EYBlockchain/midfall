import Midfall.Compiler.Coverage.VkBase

/-! Exact Direct tables. In particular a header ordinal counts the entries with no label too. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkDirectG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkDirectG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk

variable {i : Inputs} {gi : DeciderRequest.Model} {m : ConstraintSystemMeta}
  {x : Release.Pinned.Request} {q : DeciderRequest.Input}
  {t : Decider.Target} {c : Codegen.Target}

def direct (i : Inputs) (ts : List VkTableWord) : Halo2VerifyingKey :=
  { base i with
    constants := header i ++ ts.map fun w => ("quotient_const",w.value)
    quotientConstOffsetWords := some 31
    quotientConstWords := ts.length
    quotientProgramOffsetWords := some (31+ts.length)
    quotientConstLabels := ts.map (·.label)
    quotientConstHeaders := ts.zipIdx.filterMap fun (w,j) =>
      if w.headers.isEmpty then none else some (j,w.headers) }

theorem direct_shape (i : Inputs) (ts : List VkTableWord) : Shape i (direct i ts) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change (header i ++ _).take 31 = _
  conv_lhs => arg 1; rw [← header_length i]
  rw [List.take_left]

theorem direct_sections (i : Inputs) (ts : List VkTableWord) :
    Sections (direct i ts) 31 ts.length 0 := by
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl⟩
  simp [direct,header_length]

theorem direct_ok (h : Valid i) (ts : List VkTableWord) :
    generateVkDirect (P := pairingC) Release.Pinned.codecs i ts = .ok (direct i ts) := by
  let v := direct i ts
  let l := payload 31 ts.length 0 v.fixedComms.length v.permutationComms.length
  have hs : Sections v 31 ts.length 0 := direct_sections i ts
  have he : l.totalBytes = v.len := (payload_size ..).trans hs.size.symm
  have hl : (base i).constants.length = 31 := header_length i
  simp only [generateVkDirect,base_ok h,hl,forVk,const_offset,program_offset,
    bind,Except.bind,unwrapAt]
  erw [beq_iff_eq.mpr he,hs.validate]
  rfl


end Vk

#assert_axioms Vk.direct_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.direct_sections [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.direct_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

