import Midfall.Compiler.Backend.Region

/-!
Fixed opening and closing text of the generated verifier.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Lex

open Midfall Midfall.Generator


open Scope Scope.Grammar

set_option maxRecDepth 32768
set_option maxHeartbeats 1300000

noncomputable def lead : {cs : Chars // vhPrologue.toList = cs} :=
  ⟨_,by delta vhPrologue; simp only [Text.literalChars]; rfl⟩

def openingWords : Source.Toks := Source.start "Halo2Verifier" ++ Source.failures

theorem start_source : source lead.val openingWords = true := by decide +kernel

theorem start_exact : check start lead.val openingWords = true := by decide +kernel

theorem opening_ok : Prefix lead.val openingWords := initial start_source start_exact

#assert_axioms opening_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Lex
