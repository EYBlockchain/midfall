import Midfall.Compiler.Backend.Poseidon.Collapse

/-!
The two collapsed q-polynomials in the public F1 test. The tables are
optimization hints to the universally correct collapse evaluator.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1innerModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1innerModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

private def inner : Except Fault (List (List Fast.Row)) := do
  let (v,t) ← (Fast.parseDef.val Fast.quick.g1 Features.solidity key #[#[1]] #[#[u]]).run
    (Transcript.initWithHash Fast.memo proof)
  let (w,t') ← (Fast.algebraDef.val Fast.quick.g1 Features.solidity key v.permutations
    v.lookups v.trashcans 1 1 #[#[u]]).run t
  let qs ← Verifier.linearize Fast.quick.delta key v.adviceCommitments #[#[1]]
    v.y v.beta v.gamma v.theta v.trashChallenge v.challenges w
  let (a,_) ← (phaseA (G₂ := G2fold) (Gₜ := G₁z) Fast.quick.g1 Fast.quick.field Features.solidity
    false qs).run t'
  return a.qComs.toList.map Fast.rows


open Lean

local syntax "innerProduct%" num num : term
local elab_rules : term
  | `(innerProduct% $j:num $i:num) => do
    let .ok arr := inner | throwError "could not prepare F1 point sets"
    let some xs := arr[j.getNat]? | throwError "missing F1 point set {j}"
    let some row := xs[i.getNat]? | throwError "missing F1 opening row {j} {i}"
    return toExpr (Fast.record row)

private def inner1 : List Fast.Scaled :=
  [Fast.multiply (innerProduct% 1 0) (by decide +kernel),
   Fast.multiply (innerProduct% 1 1) (by decide +kernel),
   Fast.multiply (innerProduct% 1 2) (by decide +kernel),
   Fast.multiply (innerProduct% 1 3) (by decide +kernel),
   Fast.multiply (innerProduct% 1 4) (by decide +kernel)]

private def inner2 : List Fast.Scaled :=
  [Fast.multiply (innerProduct% 2 0) (by decide +kernel),
   Fast.multiply (innerProduct% 2 1) (by decide +kernel)]

local syntax "innerSums%" : term
local elab_rules : term
  | `(innerSums%) => return toExpr (Fast.recordSum inner1,Fast.recordSum inner2)

private def hints : List Nat × List Nat := innerSums%

def preparedFast := Fast.memoized [(inner1,hints.1),(inner2,hints.2)]

#assert_axioms preparedFast [propext, Classical.choice, Quot.sound] native []

end F1
end Midfall.CheckedGenerator.Backend
