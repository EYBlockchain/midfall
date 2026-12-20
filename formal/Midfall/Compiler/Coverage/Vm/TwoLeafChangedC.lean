import Midfall.Compiler.Coverage.Vm.TwoLeafRows

/-! Check the outer MSM rows 42 through 62 in the changed two-leaf proof. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Backend.F1

private def checkedChangedC42 := Fast.multiply (outerRow% 0 42) (by decide +kernel)
private def checkedChangedC43 := Fast.multiply (outerRow% 0 43) (by decide +kernel)
private def checkedChangedC44 := Fast.multiply (outerRow% 0 44) (by decide +kernel)
private def checkedChangedC45 := Fast.multiply (outerRow% 0 45) (by decide +kernel)
private def checkedChangedC46 := Fast.multiply (outerRow% 0 46) (by decide +kernel)
private def checkedChangedC47 := Fast.multiply (outerRow% 0 47) (by decide +kernel)
private def checkedChangedC48 := Fast.multiply (outerRow% 0 48) (by decide +kernel)
private def checkedChangedC49 := Fast.multiply (outerRow% 0 49) (by decide +kernel)
private def checkedChangedC50 := Fast.multiply (outerRow% 0 50) (by decide +kernel)
private def checkedChangedC51 := Fast.multiply (outerRow% 0 51) (by decide +kernel)
private def checkedChangedC52 := Fast.multiply (outerRow% 0 52) (by decide +kernel)
private def checkedChangedC53 := Fast.multiply (outerRow% 0 53) (by decide +kernel)
private def checkedChangedC54 := Fast.multiply (outerRow% 0 54) (by decide +kernel)
private def checkedChangedC55 := Fast.multiply (outerRow% 0 55) (by decide +kernel)
private def checkedChangedC56 := Fast.multiply (outerRow% 0 56) (by decide +kernel)
private def checkedChangedC57 := Fast.multiply (outerRow% 0 57) (by decide +kernel)
private def checkedChangedC58 := Fast.multiply (outerRow% 0 58) (by decide +kernel)
private def checkedChangedC59 := Fast.multiply (outerRow% 0 59) (by decide +kernel)
private def checkedChangedC60 := Fast.multiply (outerRow% 0 60) (by decide +kernel)
private def checkedChangedC61 := Fast.multiply (outerRow% 0 61) (by decide +kernel)
private def checkedChangedC62 := Fast.multiply (outerRow% 0 62) (by decide +kernel)

def checkedChangedC : List Fast.Scaled :=
  [checkedChangedC42, checkedChangedC43, checkedChangedC44, checkedChangedC45, checkedChangedC46, checkedChangedC47, checkedChangedC48,
   checkedChangedC49, checkedChangedC50, checkedChangedC51, checkedChangedC52, checkedChangedC53, checkedChangedC54, checkedChangedC55,
   checkedChangedC56, checkedChangedC57, checkedChangedC58, checkedChangedC59, checkedChangedC60, checkedChangedC61, checkedChangedC62]

theorem checkedChangedC_rows :
    checkedChangedC.map Fast.Scaled.row = ((proposed false).drop 42).take 21 := by
  decide +kernel

#assert_axioms checkedChangedC_rows [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
