import Midfall.Compiler.Backend.Poseidon.Field
import Midfall.Conformance.Bundle

/-!
Public F1 verifier key points. Reify the external VK bytes,
check each subgroup certificate and recompress against those bytes.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1keyModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1keyModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

open Lean

private def exported : Except String (Array Bytes) := do
  let o ← jParse (include_str "../../../../fixtures/conformance/poseidon-testsrs/vk.json")
  let fixed ← Midfall.Conformance.jHexArr o "fixed_commitments_compressed_hex"
  let sigma ← Midfall.Conformance.jHexArr o "permutation_commitments_compressed_hex"
  unless fixed.size == 19 && sigma.size == 8 do throw "key shape"
  return fixed ++ sigma

local syntax "keyPoint%" num : term
local syntax "keyBytes%" : term
local elab_rules : term
  | `(keyBytes%) => do
    let .ok xs := exported | throwError "malformed verification key"
    return toExpr (xs.toList.map (fun b => b.data.toList.map UInt8.toNat))
  | `(keyPoint% $i:num) => do
    let .ok xs := exported | throwError "malformed verification key"
    let some b := xs[i.getNat]? | throwError "key point index {i}"
    let some q := G1Affine.ofCompressed? b | throwError "key point {i}"
    let p := if q.isInfinity then (0,0) else (q.x.val,q.y.val)
    return toExpr (p, Fast.advice blsR p)

def vkPoint_0 : G₁z := Fast.checked (keyPoint% 0) (by decide +kernel)
def vkPoint_1 : G₁z := Fast.checked (keyPoint% 1) (by decide +kernel)
def vkPoint_2 : G₁z := Fast.checked (keyPoint% 2) (by decide +kernel)
def vkPoint_3 : G₁z := Fast.checked (keyPoint% 3) (by decide +kernel)
def vkPoint_4 : G₁z := Fast.checked (keyPoint% 4) (by decide +kernel)
def vkPoint_5 : G₁z := Fast.checked (keyPoint% 5) (by decide +kernel)
def vkPoint_6 : G₁z := Fast.checked (keyPoint% 6) (by decide +kernel)
def vkPoint_7 : G₁z := Fast.checked (keyPoint% 7) (by decide +kernel)
def vkPoint_8 : G₁z := Fast.checked (keyPoint% 8) (by decide +kernel)
def vkPoint_9 : G₁z := Fast.checked (keyPoint% 9) (by decide +kernel)
def vkPoint_10 : G₁z := Fast.checked (keyPoint% 10) (by decide +kernel)
def vkPoint_11 : G₁z := Fast.checked (keyPoint% 11) (by decide +kernel)
def vkPoint_12 : G₁z := Fast.checked (keyPoint% 12) (by decide +kernel)
def vkPoint_13 : G₁z := Fast.checked (keyPoint% 13) (by decide +kernel)
def vkPoint_14 : G₁z := Fast.checked (keyPoint% 14) (by decide +kernel)
def vkPoint_15 : G₁z := Fast.checked (keyPoint% 15) (by decide +kernel)
def vkPoint_16 : G₁z := Fast.checked (keyPoint% 16) (by decide +kernel)
def vkPoint_17 : G₁z := Fast.checked (keyPoint% 17) (by decide +kernel)
def vkPoint_18 : G₁z := Fast.checked (keyPoint% 18) (by decide +kernel)
def vkPoint_19 : G₁z := Fast.checked (keyPoint% 19) (by decide +kernel)
def vkPoint_20 : G₁z := Fast.checked (keyPoint% 20) (by decide +kernel)
def vkPoint_21 : G₁z := Fast.checked (keyPoint% 21) (by decide +kernel)
def vkPoint_22 : G₁z := Fast.checked (keyPoint% 22) (by decide +kernel)
def vkPoint_23 : G₁z := Fast.checked (keyPoint% 23) (by decide +kernel)
def vkPoint_24 : G₁z := Fast.checked (keyPoint% 24) (by decide +kernel)
def vkPoint_25 : G₁z := Fast.checked (keyPoint% 25) (by decide +kernel)
def vkPoint_26 : G₁z := Fast.checked (keyPoint% 26) (by decide +kernel)

def vkPoints : List G₁z :=
  [vkPoint_0, vkPoint_1, vkPoint_2, vkPoint_3, vkPoint_4, vkPoint_5,
   vkPoint_6, vkPoint_7, vkPoint_8, vkPoint_9,
   vkPoint_10, vkPoint_11, vkPoint_12, vkPoint_13, vkPoint_14, vkPoint_15,
   vkPoint_16, vkPoint_17, vkPoint_18, vkPoint_19,
   vkPoint_20, vkPoint_21, vkPoint_22, vkPoint_23, vkPoint_24, vkPoint_25,
   vkPoint_26]

def keyBytes := (keyBytes% : List (List Nat)).map (List.map Nat.toUInt8)

theorem vk_bytes :
    vkPoints.map (fun p => (g1CodecC.toCompressed p).data.toList) = keyBytes := by
  decide +kernel

#assert_axioms vk_bytes [propext, Classical.choice, Quot.sound] native []

end F1
end Midfall.CheckedGenerator.Backend
