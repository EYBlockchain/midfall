import Midfall.Compiler.Coverage.Vm.TwoLeafRows

/-! Check the outer MSM rows 21 through 41 in the original two-leaf proof. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Backend.F1

private def checkedGoodB21 := Fast.multiply (outerRow% 1 21) (by decide +kernel)
private def checkedGoodB22 := Fast.multiply (outerRow% 1 22) (by decide +kernel)
private def checkedGoodB23 := Fast.multiply (outerRow% 1 23) (by decide +kernel)
private def checkedGoodB24 := Fast.multiply (outerRow% 1 24) (by decide +kernel)
private def checkedGoodB25 := Fast.multiply (outerRow% 1 25) (by decide +kernel)
private def checkedGoodB26 := Fast.multiply (outerRow% 1 26) (by decide +kernel)
private def checkedGoodB27 := Fast.multiply (outerRow% 1 27) (by decide +kernel)
private def checkedGoodB28 := Fast.multiply (outerRow% 1 28) (by decide +kernel)
private def checkedGoodB29 := Fast.multiply (outerRow% 1 29) (by decide +kernel)
private def checkedGoodB30 := Fast.multiply (outerRow% 1 30) (by decide +kernel)
private def checkedGoodB31 := Fast.multiply (outerRow% 1 31) (by decide +kernel)
private def checkedGoodB32 := Fast.multiply (outerRow% 1 32) (by decide +kernel)
private def checkedGoodB33 := Fast.multiply (outerRow% 1 33) (by decide +kernel)
private def checkedGoodB34 := Fast.multiply (outerRow% 1 34) (by decide +kernel)
private def checkedGoodB35 := Fast.multiply (outerRow% 1 35) (by decide +kernel)
private def checkedGoodB36 := Fast.multiply (outerRow% 1 36) (by decide +kernel)
private def checkedGoodB37 := Fast.multiply (outerRow% 1 37) (by decide +kernel)
private def checkedGoodB38 := Fast.multiply (outerRow% 1 38) (by decide +kernel)
private def checkedGoodB39 := Fast.multiply (outerRow% 1 39) (by decide +kernel)
private def checkedGoodB40 := Fast.multiply (outerRow% 1 40) (by decide +kernel)
private def checkedGoodB41 := Fast.multiply (outerRow% 1 41) (by decide +kernel)

def checkedGoodB : List Fast.Scaled :=
  [checkedGoodB21, checkedGoodB22, checkedGoodB23, checkedGoodB24, checkedGoodB25, checkedGoodB26, checkedGoodB27,
   checkedGoodB28, checkedGoodB29, checkedGoodB30, checkedGoodB31, checkedGoodB32, checkedGoodB33, checkedGoodB34,
   checkedGoodB35, checkedGoodB36, checkedGoodB37, checkedGoodB38, checkedGoodB39, checkedGoodB40, checkedGoodB41]

theorem checkedGoodB_rows :
    checkedGoodB.map Fast.Scaled.row = ((proposed true).drop 21).take 21 := by
  decide +kernel

#assert_axioms checkedGoodB_rows [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
