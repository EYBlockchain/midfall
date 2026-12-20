import Midfall.Compiler.Coverage.Vm.TwoLeafPoint

/-! A block of nine F2 verification-key commitments from the public test setup. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM

open Backend.F1

def vkPoint0 : G₁z := Fast.checked (testKeyPoint% 0) (by decide +kernel)
def vkPoint1 : G₁z := Fast.checked (testKeyPoint% 1) (by decide +kernel)
def vkPoint2 : G₁z := Fast.checked (testKeyPoint% 2) (by decide +kernel)
def vkPoint3 : G₁z := Fast.checked (testKeyPoint% 3) (by decide +kernel)
def vkPoint4 : G₁z := Fast.checked (testKeyPoint% 4) (by decide +kernel)
def vkPoint5 : G₁z := Fast.checked (testKeyPoint% 5) (by decide +kernel)
def vkPoint6 : G₁z := Fast.checked (testKeyPoint% 6) (by decide +kernel)
def vkPoint7 : G₁z := Fast.checked (testKeyPoint% 7) (by decide +kernel)
def vkPoint8 : G₁z := Fast.checked (testKeyPoint% 8) (by decide +kernel)

def pointsFixedA : List G₁z :=
  [vkPoint0, vkPoint1, vkPoint2, vkPoint3, vkPoint4, vkPoint5, vkPoint6, vkPoint7, vkPoint8]

theorem pointsFixedA_bytes :
    pointsFixedA.map compressed = (keyBytes.drop 0).take 9 := by decide +kernel

#assert_axioms pointsFixedA_bytes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
