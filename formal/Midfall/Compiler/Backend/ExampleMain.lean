import Midfall.Compiler.Backend.Patch
import Midfall.Compiler.Backend.ExampleSmoke

/-!
Lexical checks for the constructor, verifier entry and fixed locals.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance mainModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance mainModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000


def constructorText : Chars := light ++ (Text.constructorChars qCtx).val

def constructorWords : Source.Toks := Source.deploy

private theorem constructor_0 : Local.verified constructorText
    constructorWords = true := by decide +kernel

theorem constructor_ok : Segment constructorText constructorWords := by
  exact Local.verified_ok constructor_0

#assert_axioms constructor_ok [propext, Classical.choice, Quot.sound] native []

def noticeText : Chars := (Text.noticeChars.val.drop 1).take 5486

def noticeWords : Source.Toks := Source.entry ++ braces (body pieces.first) ++
  Source.localVk ++ ["{"] ++ body mainGuardBlock

private theorem notice_0 : Local.verified noticeText
    noticeWords = true := by decide +kernel

theorem notice_ok : Segment noticeText noticeWords := by
  exact Local.verified_ok notice_0

#assert_axioms notice_ok [propext, Classical.choice, Quot.sound] native []

theorem notice_cut : Text.notice.toList = '\n' :: noticeText ++ ('\n' :: light) :=
  Text.noticeChars.property.trans (by decide +kernel)

def fixedLocals : {cs : Chars // vhAfterTraceAndGas.toList = cs} :=
  ⟨_,by delta vhAfterTraceAndGas; simp only [Text.literalChars]; rfl⟩

def localsText : Chars := light ++ fixedLocals.val

def localsWords : Source.Toks := body mainLocals

private theorem locals_0 : Local.verified localsText
    localsWords = true := by decide +kernel

theorem locals_ok : Segment localsText localsWords := by
  exact Local.verified_ok locals_0

#assert_axioms locals_ok [propext, Classical.choice, Quot.sound] native []
end Example
end Midfall.CheckedGenerator.Backend
