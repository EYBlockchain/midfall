import Midfall.Compiler.Coverage.Vm.TwoLeafRows

/-! Check the outer MSM rows 0 through 20 in the original two-leaf proof. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Backend.F1

private def checkedGoodA0 := Fast.multiply (outerRow% 1 0) (by decide +kernel)
private def checkedGoodA1 := Fast.multiply (outerRow% 1 1) (by decide +kernel)
private def checkedGoodA2 := Fast.multiply (outerRow% 1 2) (by decide +kernel)
private def checkedGoodA3 := Fast.multiply (outerRow% 1 3) (by decide +kernel)
private def checkedGoodA4 := Fast.multiply (outerRow% 1 4) (by decide +kernel)
private def checkedGoodA5 := Fast.multiply (outerRow% 1 5) (by decide +kernel)
private def checkedGoodA6 := Fast.multiply (outerRow% 1 6) (by decide +kernel)
private def checkedGoodA7 := Fast.multiply (outerRow% 1 7) (by decide +kernel)
private def checkedGoodA8 := Fast.multiply (outerRow% 1 8) (by decide +kernel)
private def checkedGoodA9 := Fast.multiply (outerRow% 1 9) (by decide +kernel)
private def checkedGoodA10 := Fast.multiply (outerRow% 1 10) (by decide +kernel)
private def checkedGoodA11 := Fast.multiply (outerRow% 1 11) (by decide +kernel)
private def checkedGoodA12 := Fast.multiply (outerRow% 1 12) (by decide +kernel)
private def checkedGoodA13 := Fast.multiply (outerRow% 1 13) (by decide +kernel)
private def checkedGoodA14 := Fast.multiply (outerRow% 1 14) (by decide +kernel)
private def checkedGoodA15 := Fast.multiply (outerRow% 1 15) (by decide +kernel)
private def checkedGoodA16 := Fast.multiply (outerRow% 1 16) (by decide +kernel)
private def checkedGoodA17 := Fast.multiply (outerRow% 1 17) (by decide +kernel)
private def checkedGoodA18 := Fast.multiply (outerRow% 1 18) (by decide +kernel)
private def checkedGoodA19 := Fast.multiply (outerRow% 1 19) (by decide +kernel)
private def checkedGoodA20 := Fast.multiply (outerRow% 1 20) (by decide +kernel)

def checkedGoodA : List Fast.Scaled :=
  [checkedGoodA0, checkedGoodA1, checkedGoodA2, checkedGoodA3, checkedGoodA4, checkedGoodA5, checkedGoodA6,
   checkedGoodA7, checkedGoodA8, checkedGoodA9, checkedGoodA10, checkedGoodA11, checkedGoodA12, checkedGoodA13,
   checkedGoodA14, checkedGoodA15, checkedGoodA16, checkedGoodA17, checkedGoodA18, checkedGoodA19, checkedGoodA20]

theorem checkedGoodA_rows :
    checkedGoodA.map Fast.Scaled.row = ((proposed true).drop 0).take 21 := by
  decide +kernel

#assert_axioms checkedGoodA_rows [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
