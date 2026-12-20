import Midfall.Compiler.Backend.Region
import Midfall.Compiler.Backend.Simulate
import Midfall.Compiler.Backend.KeyText

/-!
The fixed preamble of the verifying-key contract. The constructor text
starts on the next line and is checked against the generated payload.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Lex

open Midfall Midfall.Generator


open Scope Scope.Grammar

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000


noncomputable def keyLead : {cs : Chars // vkvPrologue.toList = cs} :=
  ⟨_,by delta vkvPrologue; simp only [Text.literalChars]; rfl⟩

def keyOpen : Source.Toks :=
  Source.start "Halo2VerifyingKey" ++ ["constructor","(",")","{","assembly","{"]

noncomputable def keyRest (vk : Halo2VerifyingKey) : Chars :=
  (Text.keyChars vk).val.drop (keyLead.val.length + 1)

theorem key_split (vk : Halo2VerifyingKey) :
    (renderHalo2VerifyingKey vk).toList = join keyLead.val (keyRest vk) := by
  have he : (renderHalo2VerifyingKey vk).toList = join keyLead.val
      ((renderLines vk.constructorLines).toList ++ vkvEpilogue.toList) := by
    simp only [renderHalo2VerifyingKey,String.toList_append,keyLead.property,join,
      List.append_assoc,Text.literalChars,List.cons_append,List.nil_append]
  rw [keyRest,←(Text.keyChars vk).property,he]
  simp [join,List.drop_append_of_le_length]

theorem key_start : Prefix keyLead.val keyOpen :=
  initial (by decide +kernel) (by decide +kernel)

def keyClose (a : Source.Body) := body a ++ ["}","}","}"]

theorem opening (a : Source.Body) : Grammar.key a = keyOpen ++ keyClose a := by
  simp only [Grammar.key,keyOpen,keyClose,braces,List.append_assoc]
  rfl

theorem key_scope {vk : Halo2VerifyingKey}
    (hs : region.val [] [] (Source.Key.ast vk) (Source.Key.ast vk) = true)
    (ht : Local.verified (keyRest vk) (keyClose (Source.Key.ast vk)) = true) :
    Source.key (renderHalo2VerifyingKey vk).toUTF8 = some (Source.Key.ast vk) ∧
    Scope.keyCheck (renderHalo2VerifyingKey vk).toUTF8 = true := by
  rw [←region.property] at hs
  refine key_scoped hs ?_
  rw [key_split,opening]
  exact key_start.join (Local.verified_ok ht)

#assert_axioms key_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_scope [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Lex
