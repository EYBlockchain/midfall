import Midfall.Compiler.Coverage.Vm.TwoLeafRows

/-! Check the outer MSM rows 21 through 41 in the changed two-leaf proof. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Backend.F1

private def checkedChangedB21 := Fast.multiply (outerRow% 0 21) (by decide +kernel)
private def checkedChangedB22 := Fast.multiply (outerRow% 0 22) (by decide +kernel)
private def checkedChangedB23 := Fast.multiply (outerRow% 0 23) (by decide +kernel)
private def checkedChangedB24 := Fast.multiply (outerRow% 0 24) (by decide +kernel)
private def checkedChangedB25 := Fast.multiply (outerRow% 0 25) (by decide +kernel)
private def checkedChangedB26 := Fast.multiply (outerRow% 0 26) (by decide +kernel)
private def checkedChangedB27 := Fast.multiply (outerRow% 0 27) (by decide +kernel)
private def checkedChangedB28 := Fast.multiply (outerRow% 0 28) (by decide +kernel)
private def checkedChangedB29 := Fast.multiply (outerRow% 0 29) (by decide +kernel)
private def checkedChangedB30 := Fast.multiply (outerRow% 0 30) (by decide +kernel)
private def checkedChangedB31 := Fast.multiply (outerRow% 0 31) (by decide +kernel)
private def checkedChangedB32 := Fast.multiply (outerRow% 0 32) (by decide +kernel)
private def checkedChangedB33 := Fast.multiply (outerRow% 0 33) (by decide +kernel)
private def checkedChangedB34 := Fast.multiply (outerRow% 0 34) (by decide +kernel)
private def checkedChangedB35 := Fast.multiply (outerRow% 0 35) (by decide +kernel)
private def checkedChangedB36 := Fast.multiply (outerRow% 0 36) (by decide +kernel)
private def checkedChangedB37 := Fast.multiply (outerRow% 0 37) (by decide +kernel)
private def checkedChangedB38 := Fast.multiply (outerRow% 0 38) (by decide +kernel)
private def checkedChangedB39 := Fast.multiply (outerRow% 0 39) (by decide +kernel)
private def checkedChangedB40 := Fast.multiply (outerRow% 0 40) (by decide +kernel)
private def checkedChangedB41 := Fast.multiply (outerRow% 0 41) (by decide +kernel)

def checkedChangedB : List Fast.Scaled :=
  [checkedChangedB21, checkedChangedB22, checkedChangedB23, checkedChangedB24, checkedChangedB25, checkedChangedB26, checkedChangedB27,
   checkedChangedB28, checkedChangedB29, checkedChangedB30, checkedChangedB31, checkedChangedB32, checkedChangedB33, checkedChangedB34,
   checkedChangedB35, checkedChangedB36, checkedChangedB37, checkedChangedB38, checkedChangedB39, checkedChangedB40, checkedChangedB41]

theorem checkedChangedB_rows :
    checkedChangedB.map Fast.Scaled.row = ((proposed false).drop 21).take 21 := by
  decide +kernel

#assert_axioms checkedChangedB_rows [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
