import Midfall.Compiler.Coverage.Vm.TwoLeafEncoding

/-! The full public test basis, its public G2 representation and the exact two setup checks for F2. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

theorem grid : Seeded.Grid key := by
  have hn : key.domain.n = 2^key.domain.k := by decide +kernel
  refine ⟨hn,by decide +kernel,?_⟩
  rw [hn]
  exact (rootCheck_iff _ _).mp (by decide +kernel)

noncomputable def basis : List G₁z := Seeded.points key testScalar

theorem setup : Setup key basis scaled := Seeded.setup grid testScalar

theorem basis_size : basis.length = 1048576 := setup.full.trans sizes.2.1

theorem off_grid : testScalar ^ key.domain.n ≠ 1 := by decide +kernel

theorem basis_eq :
    basis = (List.range key.domain.n).map fun j =>
      gsmul (Seeded.coefficient key.domain.n key.domain.getOmega testScalar j) g1zGen :=
  Seeded.off_domain grid.order off_grid

theorem monomials :
    (List.range key.domain.n).map (fun i =>
       srsTauCommitment basis (key.domain.getOmega ^ i)) =
    (List.range key.domain.n).map (fun i => gsmul (testScalar^i) g1zGen) :=
  Seeded.all_powers grid testScalar

#assert_axioms grid [propext, Classical.choice, Quot.sound] native []
#assert_axioms setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms basis_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms off_grid [propext, Classical.choice, Quot.sound] native []
#assert_axioms basis_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms monomials [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
