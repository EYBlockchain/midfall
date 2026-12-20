import Midfall.Compiler.Coverage.SyntaxRows
import Midfall.LoweringV3.Statements

/-! Header numerals are either decimal, short hexadecimal (an offset),
or a full 32-byte value. In particular they never straddle Solidity's
address-literal lengths. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax

open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open Backend.Lex.Local (Glyph flush scan note words)
open YulSemantics.EVM
open Midfall.LoweringV3 (cAddr)
open Midfall.LoweringV2 (Model constTableOf)

variable {cs ds : Chars} {n : Nat} {p : Ptr} {gs : List Glyph}

theorem Emits.rich (h : Emits cs gs) {P : List Parity.Token → Prop}
    (ok : P (gs.map Glyph.token)) : Lex.Rich P cs (words gs) := by
  obtain ⟨hp,hs⟩ := Lex.Local.simulate h.complete
  refine ⟨_,⟨hs,hp,Lex.Local.words_eq gs⟩,?_,ok⟩
  rw [←Lex.ordinary_iff,List.all_eq_true]
  intro t ht
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
  exact Glyph.sound (h.legal g hg)

theorem emits {ts : Toks} (p : Piece cs ts) (h : scan cs false [] [] = some gs) :
    Emits cs gs := by
  obtain ⟨_,x,_⟩ := p
  cases Option.some.inj (h.symm.trans x.complete)
  exact x

structure Printed (cs : Chars) (n : Nat) : Prop extends Numeral cs n where
  clear : Unambiguous (Glyph.number cs n).token

theorem Printed.early (h : Printed cs n) : Lex.Before [(Glyph.number cs n).token] := by
  have hb : String.ofList cs ≠ "BUILD_ID" := by
    obtain ⟨c,ds,e,hi⟩ := h.first
    intro eq
    have heads := congrArg String.toList eq
    simp only [String.toList_ofList,e,Text.literalChars] at heads
    cases heads
    contradiction
  constructor
  · intro t ht
    cases List.mem_singleton.mp (List.mem_filter.mp ht).1
    exact h.clear
  · intro t ht
    cases List.mem_singleton.mp (List.mem_filter.mp ht).1
    exact hb

theorem Printed.short (h : Numeral cs n) (hl : cs.length < 41) : Printed cs n := by
  refine ⟨h,?_⟩
  unfold Unambiguous
  rw [Glyph.token]
  split
  · exact .inl (by simpa using hl)
  · trivial

theorem Printed.nat (hn : n < 2^256) : Printed (toString n).toList n := by
  refine ⟨decimal hn,?_⟩
  have ht : (toString n).toList.take 2 ≠ ['0','x'] := by
    intro e
    have mem : 'x' ∈ (toString n).toList.take 2 := by rw [e]; decide
    exact Bool.false_ne_true (ConstText.toString_chars n 'x' (List.mem_of_mem_take mem))
  simp only [Unambiguous,Glyph.token,beq_iff_eq,ite_eq_right ht]

theorem Printed.hex (hn : n < 2^128) : Printed (hexFilter n).toList n := by
  apply Printed.short (Syntax.hex (by omega))
  have hl : (Nat.toDigits 16 n).length ≤ 32 :=
    (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr hn
  rw [Text.hex_eq,Text.hex]
  split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

theorem Printed.two (hn : n < 2^128) : Printed (hexPaddedFilter 2 n).toList n := by
  apply Printed.short (padded (by omega) le_rfl (by decide))
  have hl : (Nat.toDigits 16 n).length ≤ 32 :=
    (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr hn
  rw [Text.pad_eq,Text.paddedHex]
  split <;> simp only [List.length_append,List.length_replicate,List.length_cons,
    List.length_nil] <;> omega

theorem full_length (hn : n < 2^256) : (hexPaddedFilter 64 n).toList.length = 66 := by
  have hl : (Nat.toDigits 16 n).length ≤ 64 :=
    (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr hn
  rw [Text.pad_eq,Text.paddedHex]
  split <;> simp only [List.length_append,List.length_replicate,List.length_cons,
    List.length_nil]; omega

theorem full_kind (n : Nat) :
    (Glyph.number (hexPaddedFilter 64 n).toList n).token.kind = .hex n := by
  rw [Glyph.token,Text.pad_eq,Text.paddedHex]
  split <;> rfl

theorem Printed.full (hn : n < 2^256) : Printed (hexPaddedFilter 64 n).toList n := by
  refine ⟨padded hn (by decide) le_rfl,?_⟩
  unfold Unambiguous
  rw [full_kind]
  exact .inr (by simp only [Glyph.token,String.length_ofList,full_length hn]; decide)

structure Offset (p : Ptr) : Prop where
  integer : p.value = .integer (cAddr p)
  bound : cAddr p < 2^128

theorem Offset.showPtr (h : Offset p) : printPtr p.value = hexFilter (cAddr p) := by
  simp [h.integer,printPtr,printValue,fmtHex,not_lt_of_ge (Int.natCast_nonneg (cAddr p))]

theorem Offset.printed (h : Offset p) : Printed (printPtr p.value).toList (cAddr p) :=
  h.showPtr.symm ▸ Printed.hex h.bound

theorem Offset.of_eq (he : p.value = .integer (n : Int)) (h : n < 2^128) :
    Offset p ∧ cAddr p = n := by
  have h' : cAddr p = n := by simp [cAddr,he,Value.asUsizeNat]
  exact ⟨⟨h'.symm ▸ he,h'.symm ▸ h⟩,h'⟩

theorem Offset.add (hp : Offset p) {k : Nat} (h : cAddr p + 32*k < 2^128) :
    Offset (p.add k) ∧ cAddr (p.add k) = cAddr p + 32*k := by
  apply Offset.of_eq _ h
  rw [Ptr.add,hp.integer,Value.add]
  simp [Generator.wordBytes,mul_comm]

theorem Offset.sub (hp : Offset p) {k : Nat} (h : 32*k ≤ cAddr p) :
    Offset (p.sub k) ∧ cAddr (p.sub k) = cAddr p - 32*k := by
  apply Offset.of_eq _ (lt_of_le_of_lt (Nat.sub_le _ _) hp.bound)
  rw [Ptr.sub,hp.integer,Value.sub]
  rw [Int.ofNat_sub h]
  simp [Generator.wordBytes,mul_comm]

#assert_axioms Printed.early [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.nat [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.hex [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.full [propext, Classical.choice, Quot.sound] native []
#assert_axioms Offset.printed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Offset.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Offset.sub [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
