import Midfall.Compiler.Backend.Replace
import Midfall.Compiler.Backend.Format
import Midfall.Compiler.Backend.Text
import Midfall.Compiler.KeyConstructor

/-!
Verified fast path through the key template, lexer, parser and constructor
check. Every operation uses the existing template or parser definition
with a proved character-list implementation of its text operations.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Text

open Midfall Midfall.Generator Midfall.Lowering


def lineTail : Line → Chars
  | .code lvl s => '\n' :: (renderStmt lvl s).toList
  | .text raw => '\n' :: raw.toList
  | .tail raw => raw.toList

theorem lineTail_eq (xs : List Line) (acc : String) :
    (renderLinesFrom acc xs).toList = acc.toList ++ xs.flatMap lineTail := by
  induction xs generalizing acc with
  | nil => simp [renderLinesFrom]
  | cons x xs ih =>
    cases x <;> simp only [renderLinesFrom,ih,String.toList_append,nl,literalChars,renderLine,
      List.flatMap_cons,lineTail,List.append_assoc,List.cons_append,List.nil_append]

theorem index_sub (s : String) (i : Nat) :
    (s.replace "IDX" (toString i)).toList =
      replaceChars ['I','D','X'] (Nat.toDigits 10 i) s.toList := by
  rw [replace _ _ _ (by decide),decimal_chars]
  simp only [literalChars]

theorem indent_3 : (indentAt vkAssemblyLevel).toList = List.replicate 12 ' ' := by
  decide +kernel


set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

noncomputable def keyChars (vk : Halo2VerifyingKey) :
    {cs : Chars // (renderHalo2VerifyingKey vk).toList = cs} :=
  ⟨_,by
    delta renderHalo2VerifyingKey vkvPrologue vkvEpilogue
      Halo2VerifyingKey.constructorLines Halo2VerifyingKey.constructorBodyLines
      Halo2VerifyingKey.constructorReturnLines vkLeadingCommentLines vkConstantLines
      vkSetupLines vkCommLines vkPayloadWordLine
    simp only [String.toList_append,List.cons_append,List.nil_append,renderLines,lineTail_eq,List.flatMap_append,
      List.flatMap_assoc,List.flatMap_map,List.map_cons,List.map_nil,
      List.flatMap_cons,List.flatMap_nil,lineTail,renderLine]
    simp only [index_sub,decimal_chars,hex_eq,pad_eq,indent_3,literalChars]
    rfl⟩


noncomputable def read :
    {f : Source.Toks → Option (Source.Body × Source.Toks) // Source.readBlock = f} :=
  ⟨_,by
    delta Source.readBlock YulParse.parseBlock
      YulParse.parseStmts._f YulParse.parseStmt._f YulParse.parseBlock._f YulParse.parseCases._f
      YulParse.identList YulParse.identList._f YulParse.parseExpr
      YulParse.parseExpr._f YulParse.parseArgs._f YulParse.litOf
    rw [num_eq,ident_eq,number_eq]⟩


noncomputable def key (cs : Chars) : Option Source.Body := do
  let ts ← Source.eat (Source.start "Halo2VerifyingKey" ++
    ["constructor", "(", ")", "{", "assembly"])
    (← scanned.val cs false [] [])
  let (b,ts) ← read.val ts
  guard (ts == ["}", "}"])
  return b

theorem key_eq (s : String) : Source.key s.toUTF8 = key s.toList := by
  rw [Source.key,Source.lex_utf8,Source.tokens,scanned.property,read.property]
  rfl

noncomputable def checkedKey (vk : Halo2VerifyingKey) : Bool :=
  match key (keyChars vk).val with
  | some b => decide (vk.runtimeLen < 2^200) && YulSemantics.SyntaxEq.stmtsBeq b (Source.Key.ast vk)
  | none => false

theorem checkedKey_eq (vk : Halo2VerifyingKey) :
    Source.Key.check (renderHalo2VerifyingKey vk).toUTF8 vk = checkedKey vk := by
  rw [Source.Key.check,key_eq,(keyChars vk).property]
  rfl

#assert_axioms checkedKey_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Text
