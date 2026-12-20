import Midfall.Compiler.Coverage.Domain
import Midfall.Compiler.Backend.Poseidon.Field
import Midfall.Compiler.WidenedWitness.Flat

/-! Byte literals and point witnesses for the two-leaf public-test decider. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Lean

/-- Literal export bytes. The elaborator only reifies a byte list. -/
scoped syntax "ivcBytes%" str : term
elab_rules : term
  | `(ivcBytes% $h:str) => do
    let s := h.getString
    unless s.length % 2 == 0 && s.toList.all (fun c =>
        c.isDigit || ('a' ≤ c && c ≤ 'f')) do
      throwError "expected lowercase hex in complete octets"
    let bytes := toExpr ((hexToBytes s).data.toList.map UInt8.toNat)
    return bytes

def octets (xs : List Nat) : Bytes := ⟨⟨xs.map Nat.toUInt8⟩⟩

/-- Transcript and trace point advice is always rechecked by `Fast.checked`. -/
private def pointAdvice (bs : Bytes) (offset : Nat) : Option (Backend.F1.Fast.Pair ×
    Backend.F1.Fast.Advice) := do
  let q ← G1Affine.ofCompressed? (bs.extract offset (offset+48))
  let p := if q.isInfinity then (0,0) else (q.x.val,q.y.val)
  some (p,Backend.F1.Fast.advice blsR p)

def messagePoint (bs : Bytes) (i : Nat) : Option (Backend.F1.Fast.Pair ×
    Backend.F1.Fast.Advice) :=
  pointAdvice bs (if i < 32 then 48 * i else if i = 32 then 4800 else 5008)


end Midfall.CheckedGenerator.Coverage.TwoLeaf
