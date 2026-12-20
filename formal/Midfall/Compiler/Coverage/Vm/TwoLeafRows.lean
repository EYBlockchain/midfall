import Midfall.Compiler.Coverage.Vm.TwoLeafTable

/-! Scalar multiplication witnesses for the right-hand side of both outer KZG checks. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Lean Backend.F1

scoped syntax "outerRow%" num num : term
elab_rules : term
  | `(outerRow% $b:num $i:num) => do
    let some r := (proposed (b.getNat = 1))[i.getNat]? | throwError "absent MSM row {i}"
    return toExpr (Fast.record r)

theorem row_count (b : Bool) : (proposed b).length = 63 := by
  cases b <;> decide +kernel

#assert_axioms row_count [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
