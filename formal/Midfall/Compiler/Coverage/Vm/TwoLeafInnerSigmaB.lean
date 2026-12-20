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

def vkPoint36 : G₁z := Fast.checked (testLeafKeyPoint% 36) (by decide +kernel)
def vkPoint37 : G₁z := Fast.checked (testLeafKeyPoint% 37) (by decide +kernel)
def vkPoint38 : G₁z := Fast.checked (testLeafKeyPoint% 38) (by decide +kernel)
def vkPoint39 : G₁z := Fast.checked (testLeafKeyPoint% 39) (by decide +kernel)
def vkPoint40 : G₁z := Fast.checked (testLeafKeyPoint% 40) (by decide +kernel)
def vkPoint41 : G₁z := Fast.checked (testLeafKeyPoint% 41) (by decide +kernel)
def vkPoint42 : G₁z := Fast.checked (testLeafKeyPoint% 42) (by decide +kernel)
def vkPoint43 : G₁z := Fast.checked (testLeafKeyPoint% 43) (by decide +kernel)
def vkPoint44 : G₁z := Fast.checked (testLeafKeyPoint% 44) (by decide +kernel)

def pointsSigmaB : List G₁z :=
  [vkPoint36, vkPoint37, vkPoint38, vkPoint39, vkPoint40, vkPoint41, vkPoint42, vkPoint43, vkPoint44]

theorem pointsSigmaB_bytes :
    pointsSigmaB.map compressed = (keyBytes.drop 36).take 9 := by decide +kernel

#assert_axioms pointsSigmaB_bytes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf.Leaf
