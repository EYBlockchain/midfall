import Midfall.Compiler.Coverage.Vm.TwoLeafConnect

/-! The paired request checker and every retained monomial agree for the two actual public test keys. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Production (Downsize Joint canonical_setup shared aligned header aligned_iff pairCheck
  fullPairCheck)
open Production.PublicTest (wide_setup wide_input)

theorem headers : aligned (header Leaf.ceremony) (header ceremony) = true :=
  aligned_iff.mpr ⟨Leaf.closed_setup.full,closed_setup.full,by decide +kernel,rfl⟩

theorem linked :
    LinkedKeys Leaf.ceremony ceremony input Leaf.request model :=
  link_grids (x := Leaf.key) (y := key) (τ := testScalar) (p := publicPoint)
    publicPoint_bytes Leaf.grid grid (by decide +kernel)

theorem common (t : Decider.Target) : Production.Shared Leaf.request.input (model t) :=
  linked.common t

theorem downsized (t : Decider.Target) : Downsize Leaf.request.input (model t) :=
  linked.downsized t

theorem frames : Leaf.ceremony.frame = ceremony.frame := linked.frames

theorem joint (t : Decider.Target) :
    Joint Backend.product (Ceremony.encode Leaf.ceremony) (DeciderRequest.encode input)
      Leaf.request (model t) := linked.joint t

theorem closed_pair :
    Leaf.basis.length = 2^19 ∧ basis.length = 2^20 ∧
    pairCheck (Ceremony.encode Leaf.ceremony) (DeciderRequest.encode input)
      (some ceremony.frame) = true ∧
    fullPairCheck (Ceremony.encode Leaf.ceremony) (DeciderRequest.encode input) = true ∧
    Downsize Leaf.request.input (model .qvm) ∧ Backend.product ceremony.frame = true :=
  ⟨Leaf.basis_size,basis_size,linked.paired,linked.full,linked.downsized .qvm,closed_setup.valid.1⟩

#assert_axioms linked [propext, Classical.choice, Quot.sound] native []
#assert_axioms headers [propext, Classical.choice, Quot.sound] native []
#assert_axioms common [propext, Classical.choice, Quot.sound] native []
#assert_axioms downsized [propext, Classical.choice, Quot.sound] native []
#assert_axioms frames [propext, Classical.choice, Quot.sound] native []
#assert_axioms joint [propext, Classical.choice, Quot.sound] native []
#assert_axioms closed_pair [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
