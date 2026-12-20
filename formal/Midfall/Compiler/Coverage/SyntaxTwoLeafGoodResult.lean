import Midfall.Compiler.Coverage.SyntaxTwoLeafGoodInner

/-! Exact consumption and rows of the two-leaf native preparation. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace Good

theorem checked : resultShape true checkedResult.val = true := by decide +kernel

theorem preparedShape : resultShape true (native true) = true := by
  rw [checkedResult.property]
  exact checked

end Good

#assert_axioms Good.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Good.preparedShape [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
