import Midfall.Compiler.Coverage.SyntaxTwoLeafGoodData

/-! Checked subgroup elements in transcript order. -/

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

local syntax "ivcProofPoint%" num : term
local elab_rules : term
  | `(ivcProofPoint% $i:num) => do
    let some p := messagePoint proof i.getNat | throwError "malformed point {i}"
    return toExpr p

def point0 : G₁z := Fast.checked (ivcProofPoint% 0) (by decide +kernel)
def point1 : G₁z := Fast.checked (ivcProofPoint% 1) (by decide +kernel)
def point2 : G₁z := Fast.checked (ivcProofPoint% 2) (by decide +kernel)
def point3 : G₁z := Fast.checked (ivcProofPoint% 3) (by decide +kernel)
def point4 : G₁z := Fast.checked (ivcProofPoint% 4) (by decide +kernel)
def point5 : G₁z := Fast.checked (ivcProofPoint% 5) (by decide +kernel)
def point6 : G₁z := Fast.checked (ivcProofPoint% 6) (by decide +kernel)
def point7 : G₁z := Fast.checked (ivcProofPoint% 7) (by decide +kernel)
def point8 : G₁z := Fast.checked (ivcProofPoint% 8) (by decide +kernel)
def point9 : G₁z := Fast.checked (ivcProofPoint% 9) (by decide +kernel)
def point10 : G₁z := Fast.checked (ivcProofPoint% 10) (by decide +kernel)
def point11 : G₁z := Fast.checked (ivcProofPoint% 11) (by decide +kernel)
def point12 : G₁z := Fast.checked (ivcProofPoint% 12) (by decide +kernel)
def point13 : G₁z := Fast.checked (ivcProofPoint% 13) (by decide +kernel)
def point14 : G₁z := Fast.checked (ivcProofPoint% 14) (by decide +kernel)
def point15 : G₁z := Fast.checked (ivcProofPoint% 15) (by decide +kernel)
def point16 : G₁z := Fast.checked (ivcProofPoint% 16) (by decide +kernel)
def point17 : G₁z := Fast.checked (ivcProofPoint% 17) (by decide +kernel)
def point18 : G₁z := Fast.checked (ivcProofPoint% 18) (by decide +kernel)
def point19 : G₁z := Fast.checked (ivcProofPoint% 19) (by decide +kernel)
def point20 : G₁z := Fast.checked (ivcProofPoint% 20) (by decide +kernel)
def point21 : G₁z := Fast.checked (ivcProofPoint% 21) (by decide +kernel)
def point22 : G₁z := Fast.checked (ivcProofPoint% 22) (by decide +kernel)
def point23 : G₁z := Fast.checked (ivcProofPoint% 23) (by decide +kernel)
def point24 : G₁z := Fast.checked (ivcProofPoint% 24) (by decide +kernel)
def point25 : G₁z := Fast.checked (ivcProofPoint% 25) (by decide +kernel)
def point26 : G₁z := Fast.checked (ivcProofPoint% 26) (by decide +kernel)
def point27 : G₁z := Fast.checked (ivcProofPoint% 27) (by decide +kernel)
def point28 : G₁z := Fast.checked (ivcProofPoint% 28) (by decide +kernel)
def point29 : G₁z := Fast.checked (ivcProofPoint% 29) (by decide +kernel)
def point30 : G₁z := Fast.checked (ivcProofPoint% 30) (by decide +kernel)
def point31 : G₁z := Fast.checked (ivcProofPoint% 31) (by decide +kernel)
def point32 : G₁z := Fast.checked (ivcProofPoint% 32) (by decide +kernel)
def point33 : G₁z := Fast.checked (ivcProofPoint% 33) (by decide +kernel)

def points : List G₁z :=
  [point0, point1, point2, point3, point4, point5,
   point6, point7, point8, point9, point10, point11,
   point12, point13, point14, point15, point16, point17,
   point18, point19, point20, point21, point22, point23,
   point24, point25, point26, point27, point28, point29,
   point30, point31, point32, point33]

theorem point_count : points.length = 34 := by decide +kernel

end Good

#assert_axioms Good.points [propext, Classical.choice, Quot.sound] native []
#assert_axioms Good.point_count [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
