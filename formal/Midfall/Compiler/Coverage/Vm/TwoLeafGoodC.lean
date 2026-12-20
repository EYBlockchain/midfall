import Midfall.Compiler.Coverage.Vm.TwoLeafRows

/-! Check the outer MSM rows 42 through 62 in the original two-leaf proof. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Backend.F1

private def checkedGoodC42 := Fast.multiply (outerRow% 1 42) (by decide +kernel)
private def checkedGoodC43 := Fast.multiply (outerRow% 1 43) (by decide +kernel)
private def checkedGoodC44 := Fast.multiply (outerRow% 1 44) (by decide +kernel)
private def checkedGoodC45 := Fast.multiply (outerRow% 1 45) (by decide +kernel)
private def checkedGoodC46 := Fast.multiply (outerRow% 1 46) (by decide +kernel)
private def checkedGoodC47 := Fast.multiply (outerRow% 1 47) (by decide +kernel)
private def checkedGoodC48 := Fast.multiply (outerRow% 1 48) (by decide +kernel)
private def checkedGoodC49 := Fast.multiply (outerRow% 1 49) (by decide +kernel)
private def checkedGoodC50 := Fast.multiply (outerRow% 1 50) (by decide +kernel)
private def checkedGoodC51 := Fast.multiply (outerRow% 1 51) (by decide +kernel)
private def checkedGoodC52 := Fast.multiply (outerRow% 1 52) (by decide +kernel)
private def checkedGoodC53 := Fast.multiply (outerRow% 1 53) (by decide +kernel)
private def checkedGoodC54 := Fast.multiply (outerRow% 1 54) (by decide +kernel)
private def checkedGoodC55 := Fast.multiply (outerRow% 1 55) (by decide +kernel)
private def checkedGoodC56 := Fast.multiply (outerRow% 1 56) (by decide +kernel)
private def checkedGoodC57 := Fast.multiply (outerRow% 1 57) (by decide +kernel)
private def checkedGoodC58 := Fast.multiply (outerRow% 1 58) (by decide +kernel)
private def checkedGoodC59 := Fast.multiply (outerRow% 1 59) (by decide +kernel)
private def checkedGoodC60 := Fast.multiply (outerRow% 1 60) (by decide +kernel)
private def checkedGoodC61 := Fast.multiply (outerRow% 1 61) (by decide +kernel)
private def checkedGoodC62 := Fast.multiply (outerRow% 1 62) (by decide +kernel)

def checkedGoodC : List Fast.Scaled :=
  [checkedGoodC42, checkedGoodC43, checkedGoodC44, checkedGoodC45, checkedGoodC46, checkedGoodC47, checkedGoodC48,
   checkedGoodC49, checkedGoodC50, checkedGoodC51, checkedGoodC52, checkedGoodC53, checkedGoodC54, checkedGoodC55,
   checkedGoodC56, checkedGoodC57, checkedGoodC58, checkedGoodC59, checkedGoodC60, checkedGoodC61, checkedGoodC62]

theorem checkedGoodC_rows :
    checkedGoodC.map Fast.Scaled.row = ((proposed true).drop 42).take 21 := by
  decide +kernel

#assert_axioms checkedGoodC_rows [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
