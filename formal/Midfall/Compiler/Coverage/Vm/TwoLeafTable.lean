import Midfall.Compiler.Coverage.SyntaxTwoLeafNative

/-! Proposed right-hand MSM rows for both public F2 calls. Their equality to the actual preparations is a separate kernel obligation. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Lean
open Backend.F1

private def extract (b : Bool) : Except String (List Fast.Row) := do
  let .ok (d,_) := native b | throw "outer preparation did not return a guard"
  return Fast.rows d.right

local syntax "twoLeafRows%" : term
local elab_rules : term
  | `(twoLeafRows%) => do
    let .ok good := extract true | throwError "could not prepare good F2 call"
    let .ok bad := extract false | throwError "could not prepare changed F2 call"
    return toExpr (good,bad)

def candidates : List Fast.Row × List Fast.Row := twoLeafRows%

def proposed (b : Bool) : List Fast.Row := if b then candidates.1 else candidates.2

def right (b : Bool) : List Fast.Scaled :=
  (proposed b).map fun row => ⟨row,Fast.scale row,rfl⟩

theorem right_rows (b : Bool) : (right b).map Fast.Scaled.row = proposed b := by
  simp [right,Function.comp_def]

#assert_axioms right_rows [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
