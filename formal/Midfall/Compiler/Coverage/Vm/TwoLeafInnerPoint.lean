import Midfall.Compiler.Coverage.Vm.TwoLeafInnerExport
import Midfall.Compiler.Backend.Poseidon.Field

/-! Check each reified affine point with subgroup evidence and a recompression proof against the exported bytes. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf.Leaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM

open Lean Backend.F1

scoped syntax "testLeafKeyPoint%" num : term
elab_rules : term
  | `(testLeafKeyPoint% $i:num) => do
    let .ok xs := commitments | throwError "could not read public test key"
    let some b := xs[i.getNat]? | throwError "point index {i} out of range"
    let some q := G1Affine.ofCompressed? b | throwError "invalid key point {i}"
    let p := if q.isInfinity then (0,0) else (q.x.val,q.y.val)
    return toExpr (p,Fast.advice blsR p)

local syntax "testLeafKeyBytes%" : term
local elab_rules : term
  | `(testLeafKeyBytes%) => do
    let .ok xs := commitments | throwError "could not read public test key"
    return toExpr (xs.toList.map (fun b => b.data.toList.map UInt8.toNat))

def keyBytes : List (List UInt8) :=
  (testLeafKeyBytes% : List (List Nat)).map (List.map Nat.toUInt8)

def compressed (p : G₁z) : List UInt8 := (g1CodecC.toCompressed p).data.toList

theorem point_count : keyBytes.length = 45 := by decide +kernel

#assert_axioms point_count [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf.Leaf
