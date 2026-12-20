import Midfall.Compiler.Backend.Linear
import Midfall.Compiler.Backend.ExampleSmoke

/-!
The lexical certificate for the Direct numerator.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance directCharsModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance directCharsModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000

theorem d_simple : Text.Simple dCtx := by decide +kernel

def directBlock : {cs : Chars // (Direct.blockText dOutput.build).toList = cs} :=
  ⟨_,Text.rendered _⟩


def directQuotientText : Chars := light ++ directBlock.val ++ (Text.trailingChars dCtx).val

def directQuotientWords : Source.Toks := body direct.numerator ++ body pieces.linear

private theorem directQuotient_0 : Local.verified directQuotientText
    directQuotientWords = true := by decide +kernel

theorem directQuotient_ok : Segment directQuotientText directQuotientWords := by
  exact Local.verified_ok directQuotient_0

#assert_axioms directQuotient_ok [propext, Classical.choice, Quot.sound] native []
end Example
end Midfall.CheckedGenerator.Backend
