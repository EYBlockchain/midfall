import Midfall.Compiler.Coverage.Vm.TwoLeafInnerKey
import Midfall.Compiler.Coverage.Vm.TwoLeafReport

/-! The independent leaf key has the full 2¹⁹-point Lagrange basis for the same public setup as the decider. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace Leaf

theorem grid : Seeded.Grid key := by
  have hn : key.domain.n = 2^key.domain.k := by decide +kernel
  refine ⟨hn,by decide +kernel,?_⟩
  rw [hn]
  exact (rootCheck_iff _ _).mp (by decide +kernel)

noncomputable def basis : List G₁z := Seeded.points key testScalar

theorem setup : Setup key basis scaled := Seeded.setup grid testScalar

theorem basis_size : basis.length = 524288 := setup.full.trans exported_field.2.1

theorem off_grid : testScalar ^ key.domain.n ≠ 1 := by decide +kernel

theorem basis_eq :
    basis = (List.range key.domain.n).map fun j =>
      gsmul (Seeded.coefficient key.domain.n key.domain.getOmega testScalar j) g1zGen :=
  Seeded.off_domain grid.order off_grid

noncomputable def ceremony : Ceremony.Input := ⟨key,basis,publicPoint,61,none⟩

theorem closed_setup : Production.PublicTest.Closed ceremony scaled :=
  pinned publicPoint_bytes setup grid 61

noncomputable def request := ceremony.typed scaled

end Leaf

theorem shared_roots : domain.omega^2 = Leaf.domain.omega := by decide +kernel

#assert_axioms Leaf.grid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Leaf.setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Leaf.basis_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Leaf.off_grid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Leaf.basis_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Leaf.closed_setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms shared_roots [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
