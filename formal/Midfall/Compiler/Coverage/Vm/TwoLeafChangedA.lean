import Midfall.Compiler.Coverage.Vm.TwoLeafRows

/-! Check the outer MSM rows 0 through 20 in the changed two-leaf proof. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Backend.F1

private def checkedChangedA0 := Fast.multiply (outerRow% 0 0) (by decide +kernel)
private def checkedChangedA1 := Fast.multiply (outerRow% 0 1) (by decide +kernel)
private def checkedChangedA2 := Fast.multiply (outerRow% 0 2) (by decide +kernel)
private def checkedChangedA3 := Fast.multiply (outerRow% 0 3) (by decide +kernel)
private def checkedChangedA4 := Fast.multiply (outerRow% 0 4) (by decide +kernel)
private def checkedChangedA5 := Fast.multiply (outerRow% 0 5) (by decide +kernel)
private def checkedChangedA6 := Fast.multiply (outerRow% 0 6) (by decide +kernel)
private def checkedChangedA7 := Fast.multiply (outerRow% 0 7) (by decide +kernel)
private def checkedChangedA8 := Fast.multiply (outerRow% 0 8) (by decide +kernel)
private def checkedChangedA9 := Fast.multiply (outerRow% 0 9) (by decide +kernel)
private def checkedChangedA10 := Fast.multiply (outerRow% 0 10) (by decide +kernel)
private def checkedChangedA11 := Fast.multiply (outerRow% 0 11) (by decide +kernel)
private def checkedChangedA12 := Fast.multiply (outerRow% 0 12) (by decide +kernel)
private def checkedChangedA13 := Fast.multiply (outerRow% 0 13) (by decide +kernel)
private def checkedChangedA14 := Fast.multiply (outerRow% 0 14) (by decide +kernel)
private def checkedChangedA15 := Fast.multiply (outerRow% 0 15) (by decide +kernel)
private def checkedChangedA16 := Fast.multiply (outerRow% 0 16) (by decide +kernel)
private def checkedChangedA17 := Fast.multiply (outerRow% 0 17) (by decide +kernel)
private def checkedChangedA18 := Fast.multiply (outerRow% 0 18) (by decide +kernel)
private def checkedChangedA19 := Fast.multiply (outerRow% 0 19) (by decide +kernel)
private def checkedChangedA20 := Fast.multiply (outerRow% 0 20) (by decide +kernel)

def checkedChangedA : List Fast.Scaled :=
  [checkedChangedA0, checkedChangedA1, checkedChangedA2, checkedChangedA3, checkedChangedA4, checkedChangedA5, checkedChangedA6,
   checkedChangedA7, checkedChangedA8, checkedChangedA9, checkedChangedA10, checkedChangedA11, checkedChangedA12, checkedChangedA13,
   checkedChangedA14, checkedChangedA15, checkedChangedA16, checkedChangedA17, checkedChangedA18, checkedChangedA19, checkedChangedA20]

theorem checkedChangedA_rows :
    checkedChangedA.map Fast.Scaled.row = ((proposed false).drop 0).take 21 := by
  decide +kernel

#assert_axioms checkedChangedA_rows [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
