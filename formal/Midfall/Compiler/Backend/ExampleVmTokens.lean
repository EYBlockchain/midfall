import Midfall.Compiler.Backend.ExampleCode
import Midfall.Compiler.Backend.Linear

/-!
Lexical checks for the quotient and linearization in both modes.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance numeratorModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance numeratorModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000


theorem q_simple : Text.Simple qCtx := by decide +kernel



def vmQuotientText : Chars := light ++ (prefixChars.val ++ programChars.val) ++
  (Text.trailingChars qCtx).val

def vmQuotientWords : Source.Toks := body vm.numerator ++ body pieces.linear

private theorem vmQuotient_0 : Local.verified (vmQuotientText.take 5026)
    (vmQuotientWords.take 23) = true := by decide +kernel

private theorem vmQuotient_1 : Local.verified ((vmQuotientText.drop 5027).take 5065)
    ((vmQuotientWords.drop 23).take 198) = true := by decide +kernel

private theorem vmQuotient_2 : Local.verified (((vmQuotientText.drop 5027).drop 5066).take 5094)
    (((vmQuotientWords.drop 23).drop 198).take 213) = true := by decide +kernel

private theorem vmQuotient_3 : Local.verified (((vmQuotientText.drop 5027).drop 5066).drop 5095)
    (((vmQuotientWords.drop 23).drop 198).drop 213) = true := by decide +kernel

theorem vmQuotient_ok : Segment vmQuotientText vmQuotientWords := by
  refine cut 5026 23 (by decide +kernel) (Local.verified_ok vmQuotient_0) ?_
  refine cut 5065 198 (by decide +kernel) (Local.verified_ok vmQuotient_1) ?_
  refine cut 5094 213 (by decide +kernel) (Local.verified_ok vmQuotient_2) ?_
  exact Local.verified_ok vmQuotient_3

#assert_axioms vmQuotient_ok [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
