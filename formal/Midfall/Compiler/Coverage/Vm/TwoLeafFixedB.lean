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

def vkPoint9 : G₁z := Fast.checked (testKeyPoint% 9) (by decide +kernel)
def vkPoint10 : G₁z := Fast.checked (testKeyPoint% 10) (by decide +kernel)
def vkPoint11 : G₁z := Fast.checked (testKeyPoint% 11) (by decide +kernel)
def vkPoint12 : G₁z := Fast.checked (testKeyPoint% 12) (by decide +kernel)
def vkPoint13 : G₁z := Fast.checked (testKeyPoint% 13) (by decide +kernel)
def vkPoint14 : G₁z := Fast.checked (testKeyPoint% 14) (by decide +kernel)
def vkPoint15 : G₁z := Fast.checked (testKeyPoint% 15) (by decide +kernel)
def vkPoint16 : G₁z := Fast.checked (testKeyPoint% 16) (by decide +kernel)
def vkPoint17 : G₁z := Fast.checked (testKeyPoint% 17) (by decide +kernel)

def pointsFixedB : List G₁z :=
  [vkPoint9, vkPoint10, vkPoint11, vkPoint12, vkPoint13, vkPoint14, vkPoint15, vkPoint16, vkPoint17]

theorem pointsFixedB_bytes :
    pointsFixedB.map compressed = (keyBytes.drop 9).take 9 := by decide +kernel

#assert_axioms pointsFixedB_bytes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
