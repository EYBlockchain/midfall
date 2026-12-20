import Midfall.Compiler.Coverage.SyntaxTwoLeafPrepare
import Midfall.Compiler.Coverage.Vm.TwoLeafOuter

/-! Capture proposed point groups and state the exact native guard and consumption checks. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Backend.F1 Lean

local syntax "ivcGroups%" : term
local elab_rules : term
  | `(ivcGroups%) => do
    let .ok x := pointRows true | throwError "could not prepare positive point groups"
    let .ok y := pointRows false | throwError "could not prepare negative point groups"
    logInfo m!"Proposed group sizes {x.map List.length} and {y.map List.length}"
    return toExpr (x.drop 1,y.drop 1)

def groups : List (List Fast.Row) × List (List Fast.Row) := ivcGroups%

def groupsFor (b : Bool) := if b then groups.1 else groups.2

def resultShape (b : Bool) : Result → Bool
  | .error _ => false
  | .ok (d,t) => decide (t.buffer.size = t.pos ∧
      d.left.scalars.toList = [1] ∧ d.left.bases.toList.map g1zPair = [g1zPair (opening b)] ∧
      Fast.rows d.right = proposed b ∧ d.left.scalars.size = d.left.bases.size ∧
      d.right.scalars.size = d.right.bases.size)

theorem readRows {b : Bool} {z : Result} (h : resultShape b z = true) :
    ∃ d tr, z = .ok (d,tr) ∧ tr.buffer.size = tr.pos ∧
      d.left.scalars.toList = [1] ∧ d.left.bases.toList.map g1zPair = [g1zPair (opening b)] ∧
      Fast.rows d.right = (right b).map Fast.Scaled.row ∧
      d.left.scalars.size = d.left.bases.size ∧ d.right.scalars.size = d.right.bases.size := by
  cases z with
  | error => cases h
  | ok x =>
    obtain ⟨d,tr⟩ := x
    exact ⟨d,tr,rfl,by rw [right_rows]; exact of_decide_eq_true h⟩

#assert_axioms readRows [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
