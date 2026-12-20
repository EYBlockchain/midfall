import Midfall.Compiler.Backend.Poseidon.Field

/-!
Subgroup points appearing in the F1 proof, in transcript order.
Each coordinate and advice trace is untrusted input to the kernel check.
The wire-format proof compares the encoded points to the original data.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1pointsModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1pointsModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

open Lean

private def packet (i : Nat) : Option (Fast.Pair × Fast.Advice) := do
  let start := if i < 19 then i*48 else if i == 19 then 2448 else 2592
  let q ← G1Affine.ofCompressed? (proof.extract start (start+48))
  let p := if q.isInfinity then (0,0) else (q.x.val,q.y.val)
  some (p, Fast.advice blsR p)

local syntax "proofPoint%" num : term
local elab_rules : term
  | `(proofPoint% $i:num) => do
    let some p := packet i.getNat | throwError "malformed point {i}"
    return toExpr p

def point_0 : G₁z := Fast.checked (proofPoint% 0) (by decide +kernel)
def point_1 : G₁z := Fast.checked (proofPoint% 1) (by decide +kernel)
def point_2 : G₁z := Fast.checked (proofPoint% 2) (by decide +kernel)
def point_3 : G₁z := Fast.checked (proofPoint% 3) (by decide +kernel)
def point_4 : G₁z := Fast.checked (proofPoint% 4) (by decide +kernel)
def point_5 : G₁z := Fast.checked (proofPoint% 5) (by decide +kernel)
def point_6 : G₁z := Fast.checked (proofPoint% 6) (by decide +kernel)
def point_7 : G₁z := Fast.checked (proofPoint% 7) (by decide +kernel)
def point_8 : G₁z := Fast.checked (proofPoint% 8) (by decide +kernel)
def point_9 : G₁z := Fast.checked (proofPoint% 9) (by decide +kernel)
def point_10 : G₁z := Fast.checked (proofPoint% 10) (by decide +kernel)
def point_11 : G₁z := Fast.checked (proofPoint% 11) (by decide +kernel)
def point_12 : G₁z := Fast.checked (proofPoint% 12) (by decide +kernel)
def point_13 : G₁z := Fast.checked (proofPoint% 13) (by decide +kernel)
def point_14 : G₁z := Fast.checked (proofPoint% 14) (by decide +kernel)
def point_15 : G₁z := Fast.checked (proofPoint% 15) (by decide +kernel)
def point_16 : G₁z := Fast.checked (proofPoint% 16) (by decide +kernel)
def point_17 : G₁z := Fast.checked (proofPoint% 17) (by decide +kernel)
def point_18 : G₁z := Fast.checked (proofPoint% 18) (by decide +kernel)
def point_19 : G₁z := Fast.checked (proofPoint% 19) (by decide +kernel)
def point_20 : G₁z := Fast.checked (proofPoint% 20) (by decide +kernel)

def points : List G₁z :=
  [point_0, point_1, point_2, point_3, point_4, point_5,
   point_6, point_7, point_8, point_9,
   point_10, point_11, point_12, point_13, point_14, point_15,
   point_16, point_17, point_18, point_19,
   point_20]

theorem points_count : points.length = 21 := by decide +kernel

#assert_axioms points [propext, Classical.choice, Quot.sound] native []

end F1
end Midfall.CheckedGenerator.Backend
