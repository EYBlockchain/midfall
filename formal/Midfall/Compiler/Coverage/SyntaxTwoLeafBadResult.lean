import Midfall.Compiler.Coverage.SyntaxTwoLeafBadInner

/-! Exact consumption and rows of the two-leaf native preparation. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace Bad

theorem checked : resultShape false checkedResult.val = true := by decide +kernel

theorem preparedShape : resultShape false (native false) = true := by
  rw [checkedResult.property]
  exact checked

end Bad

#assert_axioms Bad.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bad.preparedShape [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
