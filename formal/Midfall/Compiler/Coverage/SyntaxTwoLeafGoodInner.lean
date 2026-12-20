import Midfall.Compiler.Coverage.SyntaxTwoLeafRows

/-! Checked products at the four point sets collapsed during opening verification. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace Good

open Lean Backend.F1

local syntax "ivcProduct%" num num : term
local elab_rules : term
  | `(ivcProduct% $j:num $i:num) => do
    let some rows := (groupsFor true)[j.getNat]? | throwError "absent point group {j}"
    let some row := rows[i.getNat]? | throwError "absent row {j} {i}"
    return toExpr (Fast.record row)

private def subgroup0 : List Fast.Scaled :=
  [Fast.multiply (ivcProduct% 0 0) (by decide +kernel),
   Fast.multiply (ivcProduct% 0 1) (by decide +kernel),
   Fast.multiply (ivcProduct% 0 2) (by decide +kernel)]

private def subgroup1 : List Fast.Scaled :=
  [Fast.multiply (ivcProduct% 1 0) (by decide +kernel),
   Fast.multiply (ivcProduct% 1 1) (by decide +kernel),
   Fast.multiply (ivcProduct% 1 2) (by decide +kernel)]

private def subgroup2 : List Fast.Scaled :=
  [Fast.multiply (ivcProduct% 2 0) (by decide +kernel),
   Fast.multiply (ivcProduct% 2 1) (by decide +kernel),
   Fast.multiply (ivcProduct% 2 2) (by decide +kernel),
   Fast.multiply (ivcProduct% 2 3) (by decide +kernel),
   Fast.multiply (ivcProduct% 2 4) (by decide +kernel),
   Fast.multiply (ivcProduct% 2 5) (by decide +kernel),
   Fast.multiply (ivcProduct% 2 6) (by decide +kernel),
   Fast.multiply (ivcProduct% 2 7) (by decide +kernel),
   Fast.multiply (ivcProduct% 2 8) (by decide +kernel),
   Fast.multiply (ivcProduct% 2 9) (by decide +kernel),
   Fast.multiply (ivcProduct% 2 10) (by decide +kernel)]

private def subgroup3 : List Fast.Scaled :=
  [Fast.multiply (ivcProduct% 3 0) (by decide +kernel),
   Fast.multiply (ivcProduct% 3 1) (by decide +kernel),
   Fast.multiply (ivcProduct% 3 2) (by decide +kernel),
   Fast.multiply (ivcProduct% 3 3) (by decide +kernel),
   Fast.multiply (ivcProduct% 3 4) (by decide +kernel)]

private def allGroups := [subgroup0,subgroup1,subgroup2,subgroup3]

local syntax "ivcSums%" : term
local elab_rules : term
  | `(ivcSums%) => return toExpr (allGroups.map Fast.recordSum)

def evidence : List Fast.Evidence := allGroups.zip (ivcSums% : List (List Nat))

def checkedResult := prepared true evidence

end Good

#assert_axioms Good.evidence [propext, Classical.choice, Quot.sound] native []
#assert_axioms Good.checkedResult [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
