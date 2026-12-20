import Midfall.Compiler.Coverage.Vm.TwoLeafGoodA
import Midfall.Compiler.Coverage.Vm.TwoLeafGoodB
import Midfall.Compiler.Coverage.Vm.TwoLeafGoodC
import Midfall.Compiler.Coverage.Vm.TwoLeafChangedA
import Midfall.Compiler.Coverage.Vm.TwoLeafChangedB
import Midfall.Compiler.Coverage.Vm.TwoLeafChangedC

/-! Join the six MSM blocks and verify both resulting affine pairs against the externally recorded outer guard. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Lean Backend.F1

def checkedRows : Bool → List Fast.Scaled
  | true => checkedGoodA ++ checkedGoodB ++ checkedGoodC
  | false => checkedChangedA ++ checkedChangedB ++ checkedChangedC

theorem checked_rows (b : Bool) :
    (checkedRows b).map Fast.Scaled.row = (TwoLeaf.right b).map Fast.Scaled.row := by
  rw [right_rows]
  cases b <;> simp only [checkedRows,List.map_append,checkedGoodA_rows,checkedGoodB_rows,
    checkedGoodC_rows,checkedChangedA_rows,checkedChangedB_rows,checkedChangedC_rows] <;> rfl

local syntax "outerSums%" num : term
local syntax "outerScale%" num : term
local elab_rules : term
  | `(outerSums% $b:num) => return toExpr (Fast.recordSum (checkedRows (b.getNat = 1)))
  | `(outerScale% $b:num) => return toExpr (Fast.advice testScalar.val (outerLeft (b.getNat = 1)))

def sums : Bool → List Nat
  | true => outerSums% 1
  | false => outerSums% 0

def leftAdvice : Bool → Fast.Advice
  | true => outerScale% 1
  | false => outerScale% 0

theorem right_pair (b : Bool) :
    Fast.sum ((checkedRows b).map Fast.Scaled.value) (TwoLeaf.sums b) = outerRight b := by
  cases b <;> decide +kernel

theorem left_scaled (b : Bool) :
    Fast.mul testScalar.val (outerLeft b) (leftAdvice b) = outerRight b := by
  cases b <;> decide +kernel

#assert_axioms checked_rows [propext, Classical.choice, Quot.sound] native []
#assert_axioms right_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms left_scaled [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
