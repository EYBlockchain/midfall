import Midfall.Compiler.Backend.Profile
import Midfall.Compiler.Backend.ExampleSmoke

/-!
Checks of the common assembly routines against their syntax.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance helpersModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance helpersModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000


def helpersText : Chars := light ++ (Text.helperChars qCtx).val

def helpersWords : Source.Toks := body pieces.helpers

private theorem helpers_0 : Local.verified (helpersText.take 5043)
    (helpersWords.take 258) = true := by decide +kernel

private theorem helpers_1 : Local.verified ((helpersText.drop 5044).take 5063)
    ((helpersWords.drop 258).take 443) = true := by decide +kernel

private theorem helpers_2 : Local.verified (((helpersText.drop 5044).drop 5064).take 5059)
    (((helpersWords.drop 258).drop 443).take 525) = true := by decide +kernel

private theorem helpers_3 : Local.verified (((helpersText.drop 5044).drop 5064).drop 5060)
    (((helpersWords.drop 258).drop 443).drop 525) = true := by decide +kernel

theorem helpers_ok : Segment helpersText helpersWords := by
  refine cut 5043 258 (by decide +kernel) (Local.verified_ok helpers_0) ?_
  refine cut 5063 443 (by decide +kernel) (Local.verified_ok helpers_1) ?_
  refine cut 5059 525 (by decide +kernel) (Local.verified_ok helpers_2) ?_
  exact Local.verified_ok helpers_3

#assert_axioms helpers_ok [propext, Classical.choice, Quot.sound] native []

def accumulatorText : Chars := light ++ (Text.accChars qCtx).val

def accumulatorWords : Source.Toks := body emitAccumulatorHelpers

private theorem accumulator_0 : Local.verified (accumulatorText.take 5093)
    (accumulatorWords.take 435) = true := by decide +kernel

private theorem accumulator_1 : Local.verified (accumulatorText.drop 5094)
    (accumulatorWords.drop 435) = true := by decide +kernel

theorem accumulator_ok : Segment accumulatorText accumulatorWords := by
  refine cut 5093 435 (by decide +kernel) (Local.verified_ok accumulator_0) ?_
  exact Local.verified_ok accumulator_1

#assert_axioms accumulator_ok [propext, Classical.choice, Quot.sound] native []
end Example
end Midfall.CheckedGenerator.Backend
