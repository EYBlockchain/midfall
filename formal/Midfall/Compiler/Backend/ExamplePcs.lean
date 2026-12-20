import Midfall.Compiler.Backend.Templates
import Midfall.Compiler.Backend.ExampleSmoke

/-!
Lexical certificate for the opening and pairing regions.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance pcsCharsModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance pcsCharsModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000


open Lean

/- The candidate rows carry no proof. Kernel equality below checks the bytes
of each generated line before the scanner can use them. -/
local syntax "pcsRows%" : term

local elab_rules : term
  | `(pcsRows%) => return toExpr (qOutput.out.model.pcsComputations.map (List.map String.toList))

def pcsRows : List (List Chars) := pcsRows%

open Lean Meta Elab Tactic in
theorem rowsQ : qOutput.out.model.pcsComputations = pcsRows.map (List.map String.ofList) := by
  run_tac do
    let g ← getMainGoal
    let some (_,_,rhs) := (← g.getType).eq? | throwError "equality expected"
    g.assign (← mkEqRefl rhs)

#assert_axioms rowsQ [propext, Classical.choice, Quot.sound] native []

open Lean Meta Elab Tactic in
private theorem same_lines :
    dOutput.result.out.model.pcsComputations = qOutput.out.model.pcsComputations := by
  run_tac do
    let g ← getMainGoal
    let some (_,_,rhs) := (← g.getType).eq? | throwError "equality expected"
    g.assign (← mkEqRefl rhs)

theorem rowsD : dOutput.result.out.model.pcsComputations = pcsRows.map (List.map String.ofList) :=
  same_lines.trans rowsQ

#assert_axioms rowsD [propext, Classical.choice, Quot.sound] native []


def openingText : Chars := light ++ (Text.pcsChars qCtx pcsRows).val

def openingWords : Source.Toks := body pieces.pcs

private theorem opening_0 : Local.verified (openingText.take 5031)
    (openingWords.take 525) = true := by decide +kernel

private theorem opening_1 : Local.verified ((openingText.drop 5032).take 5054)
    ((openingWords.drop 525).take 743) = true := by decide +kernel

private theorem opening_2 : Local.verified ((openingText.drop 5032).drop 5055)
    ((openingWords.drop 525).drop 743) = true := by decide +kernel

theorem opening_ok : Segment openingText openingWords := by
  refine cut 5031 525 (by decide +kernel) (Local.verified_ok opening_0) ?_
  refine cut 5054 743 (by decide +kernel) (Local.verified_ok opening_1) ?_
  exact Local.verified_ok opening_2

#assert_axioms opening_ok [propext, Classical.choice, Quot.sound] native []

def tailText : Chars := light ++ (Text.pairChars qCtx).val ++ ('\n' :: light) ++
  (Text.returnChars qCtx).val ++ ['\n',' ',' ',' ',' ',' ',' ',' ',' ','}','\n',' ',' ',' ',' ','}','\n','}']

def tailWords : Source.Toks := body pieces.pairing ++ body pieces.trace ++ ["}","}","}"]

private theorem tail_0 : Local.verified tailText
    tailWords = true := by decide +kernel

theorem tail_ok : Segment tailText tailWords := by
  exact Local.verified_ok tail_0

#assert_axioms tail_ok [propext, Classical.choice, Quot.sound] native []
end Example
end Midfall.CheckedGenerator.Backend
