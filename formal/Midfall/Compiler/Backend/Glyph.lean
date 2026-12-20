import Midfall.Compiler.Backend.Lossless

/-!
Shared token representation for Solidity text after the pragma.
Retain raw digits beside their values. Check spellings directly over
characters while projecting to the exact two existing token streams.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Lex.Local

open Midfall Midfall.Generator


open Scope.Grammar
open Parity (Token)

inductive Glyph where
  | identifier (cs : Chars)
  | number (cs : Chars) (n : Nat)
  | symbol (s : String)
  | quoted (s : String)
  | annotation (s : String)

def Glyph.token : Glyph → Token
  | .identifier cs => Parity.name (String.ofList cs)
  | .number cs n => ⟨String.ofList cs,if cs.take 2 == ['0','x'] then .hex n else .decimal n⟩
  | .symbol s => Parity.symbol s
  | .quoted s => Parity.quoted s
  | .annotation s => ⟨s,.annotation⟩

def Glyph.words : Glyph → Source.Toks
  | .identifier cs => [String.ofList cs]
  | .number _ n => [toString n]
  | .symbol s =>
    if s == ":=" then [":","="]
    else if s == "->" then ["-",">"]
    else [s]
  | .quoted s => [s]
  | .annotation _ => []

theorem Glyph.words_eq (g : Glyph) : g.token.project = g.words := by
  cases g with
  | identifier cs => simp only [token,Parity.name]; split <;> rfl
  | number cs n => simp only [token]; split <;> rfl
  | symbol _ | quoted _ | annotation _ => rfl

def words (gs : List Glyph) := gs.flatMap Glyph.words
def rev (gs : List Glyph) := (words gs.reverse).reverse

theorem rev_cons (x : Glyph) (xs : List Glyph) :
    rev (x :: xs) = x.words.reverse ++ rev xs := by
  simp [rev,words,List.reverse_append]

theorem words_eq (gs : List Glyph) : Parity.project (gs.map Glyph.token) = words gs := by
  simp only [Parity.project,words,List.flatMap_map,Glyph.words_eq]

def wordOK (cs : Chars) : Bool :=
  !cs.isEmpty && (cs.head?.getD «default»).isDigit == false &&
    cs.all (fun a => decide (a.toNat < 128) && (a.isAlphanum || a == '_'))

theorem wordOK_iff (cs : Chars) :
    wordOK cs = true ↔ Scope.Grammar.Word (String.ofList cs) := by
  simp only [wordOK,Scope.Grammar.Word,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    String.front_eq,String.front?_eq,String.toList_ofList,beq_iff_eq,decide_eq_true_eq,
    Bool.not_eq_true',List.isEmpty_eq_false_iff,ne_eq,←String.ofList_nil,String.ofList_inj,
    and_assoc]

def Glyph.ok : Glyph → Bool
  | .identifier cs => wordOK cs && cs != license.toList
  | .number cs n =>
      ((if cs.take 2 == ['0','x'] then
          leading cs ['0','x'] && (decide (3 ≤ cs.length) && decide (cs.length ≤ 66))
        else cs == Nat.toDigits 10 n) &&
        (numeral cs == some n && decide (n < 2^256))) && cs != license.toList
  | g => ordinary g.token

theorem Glyph.sound {g : Glyph} (h : g.ok = true) : ordinary g.token = true := by
  cases g with
  | identifier cs =>
    have he := Bool.and_eq_true_iff.mp h
    have hn : String.ofList cs ≠ license := by
      intro eq
      exact (bne_iff_ne.mp he.2) ((String.toList_ofList).symm.trans (congrArg String.toList eq))
    have hw := (wordOK_iff cs).mp he.1
    simp only [ordinary,Bool.and_eq_true,legal_iff,token,Parity.name]
    split <;> exact ⟨hw,bne_iff_ne.mpr hn,rfl⟩
  | number cs n =>
    simp only [ok,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at h
    have hn : String.ofList cs ≠ license := by
      intro eq
      exact h.2 ((String.toList_ofList).symm.trans (congrArg String.toList eq))
    simp only [ordinary,token,Bool.and_eq_true,legal_iff,bne_iff_ne]
    split
    · rename_i hp
      rw [beq_iff_eq] at hp
      simp only [ite_eq_left hp,Bool.and_eq_true,decide_eq_true_eq] at h
      refine ⟨?_,hn,by intro e; cases e⟩
      simp only [TokenOK,leading_eq,Text.literalChars,String.toList_ofList,String.length_ofList,
        numeral_eq]
      exact ⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2,h.1.2⟩
    · rename_i hp
      rw [beq_iff_eq] at hp
      simp only [ite_eq_right hp,beq_iff_eq] at h
      refine ⟨?_,hn,by intro e; cases e⟩
      simp only [TokenOK,String.toList_ofList,numeral_eq]
      exact ⟨String.toList_inj.mp (by rw [String.toList_ofList,Text.decimal_chars]; exact h.1.1),
        h.1.2⟩
  | symbol _ | quoted _ | annotation _ => exact h

#assert_axioms words_eq [propext, Quot.sound] native []
#assert_axioms Glyph.sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Lex.Local
