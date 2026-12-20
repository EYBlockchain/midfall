import Midfall.Compiler.Backend.ExampleSmoke

/-!
The point-validation pass inserts this actual block before VK loading.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance pointModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance pointModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000


open Lean Meta Elab Tactic

def checkedPoints (pv : PlanView) : String :=
  printStmt (.block (PointCheck.inner pv))

local syntax "pointSource%" : term
local elab_rules : term
  | `(pointSource%) => return toExpr (checkedPoints (renderOf input qOutput).pv).toList

def rawPoints : Lex.Chars := pointSource%

theorem q_points : checkedPoints (renderOf input qOutput).pv = String.ofList rawPoints := by
  run_tac do
    let g ← getMainGoal
    let some (_,_,rhs) := (← g.getType).eq? | throwError "equality expected"
    g.assign (← mkEqRefl rhs)

theorem d_points : checkedPoints (renderOf input dOutput.result).pv = String.ofList rawPoints := by
  run_tac do
    let g ← getMainGoal
    let some (_,_,rhs) := (← g.getType).eq? | throwError "equality expected"
    g.assign (← mkEqRefl rhs)

def pointLines : Lex.Chars := Text.margin (Text.splitChars rawPoints ['\n']) ++ ['\n']

def preflightText : Lex.Chars := pointLines.drop 1

def preflightWords : Source.Toks := body pieces.point

private theorem preflight_0 : Local.verified preflightText
    preflightWords = true := by decide +kernel

theorem preflight_ok : Segment preflightText preflightWords := by
  exact Local.verified_ok preflight_0

#assert_axioms preflight_ok [propext, Classical.choice, Quot.sound] native []

theorem preflight_source {pv : PlanView} (h : checkedPoints pv = String.ofList rawPoints) :
    (Direct.indent (PointCheck.lines pv) ++ "\n").toList = '\n' :: preflightText := by
  change (Direct.indent ((checkedPoints pv).splitOn "\n") ++ "\n").toList = _
  rw [String.toList_append,h,Text.indent_eq,Text.split]
  simp only [String.toList_ofList,List.map_map,Function.comp_def,Text.literalChars]
  change Text.margin ((Text.splitChars rawPoints ['\n']).map id) ++ ['\n'] = _
  rw [List.map_id_fun]
  exact show pointLines = '\n' :: preflightText by decide +kernel

#assert_axioms preflight_source [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
