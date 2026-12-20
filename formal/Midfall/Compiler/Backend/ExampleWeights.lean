import Midfall.Compiler.Backend.Patch
import Midfall.Compiler.Backend.ExampleSmoke

/-!
Lexical validation of the original and repaired Lagrange templates.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance weightModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance weightModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000


def oldLagText : Chars := light ++ (Text.lagChars qCtx).val

def oldLagWords : Source.Toks := body pieces.lagrange

private theorem oldLag_0 : Local.verified oldLagText
    oldLagWords = true := by decide +kernel

theorem oldLag_ok : Segment oldLagText oldLagWords := by
  exact Local.verified_ok oldLag_0

#assert_axioms oldLag_ok [propext, Classical.choice, Quot.sound] native []

def newLagText : Chars := light ++ (Text.lagPatch qCtx).val

def newLagWords : Source.Toks := body pieces.repaired

private theorem newLag_0 : Local.verified newLagText
    newLagWords = true := by decide +kernel

theorem newLag_ok : Segment newLagText newLagWords := by
  exact Local.verified_ok newLag_0

#assert_axioms newLag_ok [propext, Classical.choice, Quot.sound] native []

def gatesText : Chars := (Text.margin [ ['{'], ['}'] ] ++ ['\n']).drop 1

def gatesWords : Source.Toks := body pieces.guard

private theorem gates_0 : Local.verified gatesText
    gatesWords = true := by decide +kernel

theorem gates_ok : Segment gatesText gatesWords := by
  exact Local.verified_ok gates_0

#assert_axioms gates_ok [propext, Classical.choice, Quot.sound] native []
end Example
end Midfall.CheckedGenerator.Backend
