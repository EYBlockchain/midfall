import Midfall.Compiler.Coverage.Vm.TwoLeafInnerPoint

/-! A block of nine F2 leaf verification-key commitments from the public test setup. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf.Leaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM

open Backend.F1

def vkPoint18 : G₁z := Fast.checked (testLeafKeyPoint% 18) (by decide +kernel)
def vkPoint19 : G₁z := Fast.checked (testLeafKeyPoint% 19) (by decide +kernel)
def vkPoint20 : G₁z := Fast.checked (testLeafKeyPoint% 20) (by decide +kernel)
def vkPoint21 : G₁z := Fast.checked (testLeafKeyPoint% 21) (by decide +kernel)
def vkPoint22 : G₁z := Fast.checked (testLeafKeyPoint% 22) (by decide +kernel)
def vkPoint23 : G₁z := Fast.checked (testLeafKeyPoint% 23) (by decide +kernel)
def vkPoint24 : G₁z := Fast.checked (testLeafKeyPoint% 24) (by decide +kernel)
def vkPoint25 : G₁z := Fast.checked (testLeafKeyPoint% 25) (by decide +kernel)
def vkPoint26 : G₁z := Fast.checked (testLeafKeyPoint% 26) (by decide +kernel)

def pointsFixedC : List G₁z :=
  [vkPoint18, vkPoint19, vkPoint20, vkPoint21, vkPoint22, vkPoint23, vkPoint24, vkPoint25, vkPoint26]

theorem pointsFixedC_bytes :
    pointsFixedC.map compressed = (keyBytes.drop 18).take 9 := by decide +kernel

#assert_axioms pointsFixedC_bytes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf.Leaf
