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

def vkPoint27 : G₁z := Fast.checked (testLeafKeyPoint% 27) (by decide +kernel)
def vkPoint28 : G₁z := Fast.checked (testLeafKeyPoint% 28) (by decide +kernel)
def vkPoint29 : G₁z := Fast.checked (testLeafKeyPoint% 29) (by decide +kernel)
def vkPoint30 : G₁z := Fast.checked (testLeafKeyPoint% 30) (by decide +kernel)
def vkPoint31 : G₁z := Fast.checked (testLeafKeyPoint% 31) (by decide +kernel)
def vkPoint32 : G₁z := Fast.checked (testLeafKeyPoint% 32) (by decide +kernel)
def vkPoint33 : G₁z := Fast.checked (testLeafKeyPoint% 33) (by decide +kernel)
def vkPoint34 : G₁z := Fast.checked (testLeafKeyPoint% 34) (by decide +kernel)
def vkPoint35 : G₁z := Fast.checked (testLeafKeyPoint% 35) (by decide +kernel)

def pointsSigmaA : List G₁z :=
  [vkPoint27, vkPoint28, vkPoint29, vkPoint30, vkPoint31, vkPoint32, vkPoint33, vkPoint34, vkPoint35]

theorem pointsSigmaA_bytes :
    pointsSigmaA.map compressed = (keyBytes.drop 27).take 9 := by decide +kernel

#assert_axioms pointsSigmaA_bytes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf.Leaf
