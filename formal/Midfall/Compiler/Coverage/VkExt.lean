import Midfall.Compiler.Coverage.VkBase

/-! The in-memory layout and metadata depend on section lengths. Filling the reserved table with the actual bytes cannot change them. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkExtG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkExtG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


structure EqualSize (v w : Halo2VerifyingKey) : Prop where
  constants : v.constants.length = w.constants.length
  fixed : v.fixedComms.length = w.fixedComms.length
  perm : v.permutationComms.length = w.permutationComms.length

variable {v w : Halo2VerifyingKey}
  {P : Type} {env : VkBuildEnv P} {i : Inputs} {m : ConstraintSystemMeta}
  {n : Nat} {p : Ptr} {cfg : VerifierMemoryLayoutConfig}

theorem EqualSize.len (h : EqualSize v w) : v.len = w.len := by
  rw [Halo2VerifyingKey.len,Halo2VerifyingKey.len,h.constants,h.fixed,h.perm]

theorem EqualSize.memory (h : EqualSize v w) :
    VerifierMemoryLayout.new m v p cfg = VerifierMemoryLayout.new m w p cfg := by
  unfold VerifierMemoryLayout.new
  rw [h.len]

theorem EqualSize.data (h : EqualSize v w) (l : VerifierMemoryLayout) :
    Data.new m v l = Data.new m w l := by
  unfold Data.new
  simp only [h.constants,h.fixed]

variable (hm : env.newVerifierMemoryLayout = VerifierMemoryLayout.new)

include hm in
theorem EqualSize.memoryFor (h : EqualSize v w) :
    memoryLayoutFor env m n v p cfg = memoryLayoutFor env m n w p cfg := by
  simp only [memoryLayoutFor,hm,h.memory]

include hm in
theorem EqualSize.metaFor (h : EqualSize v w) (f : Features) :
    metaDataForVk f env m n v p = metaDataForVk f env m n w p := by
  simp only [metaDataForVk,h.memoryFor hm,h.data]

include hm in
theorem EqualSize.step (h : EqualSize v w) (f : Features) :
    metaDataReservationStep f env m n v = metaDataReservationStep f env m n w := by
  funext a j
  simp only [metaDataReservationStep,h.metaFor hm]

include hm in
theorem EqualSize.stable (h : EqualSize v w) (f : Features) :
    metaDataForStableStaticLayoutInputs f env i v =
    metaDataForStableStaticLayoutInputs f env i w := by
  simp only [metaDataForStableStaticLayoutInputs,metaDataForStableStaticLayout,h.step hm]


end Vk

#assert_axioms Vk.EqualSize.len [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.EqualSize.memory [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.EqualSize.data [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.EqualSize.memoryFor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.EqualSize.metaFor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.EqualSize.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.EqualSize.stable [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

