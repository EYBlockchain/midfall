import Midfall.Compiler.Backend.Glyph
import Midfall.Compiler.Backend.ParseWords
import Midfall.Generator.ConstText

/-!
All decimal, even-length hexadecimal, and fixed-width hexadecimal
interpolations of one word are accepted as that word. This proves
the normalization and spelling facts used by the source lexers.
-/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax

open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open YulSemantics.EVM


open Backend.Lex (Chars)
open Backend.Lex.Local (Glyph)

def WordChar (c : Char) : Prop := Source.identChar c = true ∧ c.toNat < 128

instance (c : Char) : Decidable (WordChar c) := by unfold WordChar; infer_instance

structure Numeral (cs : Chars) (n : Nat) : Prop where
  digits : ∀ c ∈ cs, WordChar c
  first : ∃ c ds, cs = c :: ds ∧ c.isDigit = true
  parsed : Source.numeral cs = some n
  spelling : (Glyph.number cs n).ok = true

variable {n pad : Nat} {cs : Chars}

private def extend (x : Nat) (c : Char) : Option Nat := do
  return x * 16 + (← Source.hexDigit c)

private theorem extend_digit (x d : Nat) (hd : d < 16) :
    extend x d.digitChar = some (x * 16 + d) := by
  have e : Source.hexDigit d.digitChar = some d := by interval_cases d <;> rfl
  rw [extend,e]
  rfl

private theorem hex_value (n : Nat) :
    (Nat.toDigits 16 n).foldlM extend 0 = some n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Nat.toDigits_eq_ite (by decide : 1 < 16)]
    split
    · rename_i hn
      rw [List.foldlM_cons,extend_digit 0 n hn,Nat.zero_mul,Nat.zero_add]
      rfl
    · rw [List.foldlM_append,ih _ (show n/16 < n by omega)]
      simp only [Option.bind_eq_bind,Option.bind_some,List.foldlM_cons,
        extend_digit _ _ (show n % 16 < 16 by omega),Nat.mul_comm _ 16,Nat.div_add_mod]
      rfl

private theorem padded_value (n k : Nat) :
    (List.replicate k '0' ++ Nat.toDigits 16 n).foldlM extend 0 = some n := by
  induction k with
  | zero => exact hex_value n
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,List.foldlM_cons]
    exact ih

private theorem hex_char {d : Nat} (hd : d < 16) : WordChar d.digitChar := by
  interval_cases d <;> decide

theorem valid_chars {b : Nat} (h : 1 < b) (hb : b ≤ 16) (n : Nat) :
    ∀ c ∈ Nat.toDigits b n, WordChar c := by
  have hchar (d : Nat) (hd : d < b) : decide (WordChar d.digitChar) = true :=
    decide_eq_true (hex_char (by omega))
  exact fun _ hc => of_decide_eq_true
    (ConstText.toDigits_chars h (fun c => decide (WordChar c)) hchar n _ hc)

private theorem hex_num (hn : n < 2^256) (k : Nat)
    (hl : k + (Nat.toDigits 16 n).length ≤ 64) :
    Numeral ('0' :: 'x' :: (List.replicate k '0' ++ Nat.toDigits 16 n)) n := by
  let ds := List.replicate k '0' ++ Nat.toDigits 16 n
  have len : ds.length = k + (Nat.toDigits 16 n).length := by simp [ds]
  have pos : 0 < ds.length := by
    rw [len]
    exact Nat.add_pos_right _ Nat.length_toDigits_pos
  have le : ds.length ≤ 64 := len ▸ hl
  have hw : Source.hexWord ds = some n := by
    have hne : ds.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.length_pos_iff.mp pos)
    simp only [Source.hexWord,hne,le,decide_true,Bool.not_false,Bool.and_true,guard_true,
      Option.bind_eq_bind]
    exact padded_value n k
  have hval : Source.numeral ('0' :: 'x' :: ds) = some n := by
    rw [Source.numeral,Source.readNumber,hw]
    simp only [Option.bind_eq_bind,Option.bind_some,hn,ite_true]
  refine ⟨?_,⟨'0',_,rfl,rfl⟩,hval,?_⟩
  · intro c hc
    simp only [List.mem_cons,List.mem_append,List.mem_replicate] at hc
    rcases hc with rfl | rfl | ⟨_,rfl⟩ | h
    · decide
    · decide
    · decide
    · exact valid_chars (by decide) le_rfl n _ h
  · change (Glyph.number ('0' :: 'x' :: ds) n).ok = true
    simp only [Glyph.ok,←Lex.numeral_eq,hval,hn,decide_true,Bool.and_eq_true,beq_iff_eq,
      bne_iff_ne]
    have take : ('0' :: 'x' :: ds).take 2 = ['0','x'] := by rfl
    rw [take,ite_eq_left rfl]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨rfl,?_,?_⟩,trivial,trivial⟩,?_⟩
    · simp; omega
    · simp; omega
    · intro e
      exact (by decide : '0' ≠ '/') (List.cons.inj e).1

private theorem len16 (hn : n < 2^256) : (Nat.toDigits 16 n).length ≤ 64 :=
  (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr hn

theorem hex (hn : n < 2^256) : Numeral (hexFilter n).toList n := by
  rw [Text.hex_eq,Text.hex]
  have h := len16 hn
  split
  · rename_i e
    have h' : (Nat.toDigits 16 n).length ≠ 64 := fun he => by rw [he] at e; contradiction
    exact hex_num hn 1 (by omega)
  · exact hex_num hn 0 (by omega)

theorem padded (hn : n < 2^256) (lo : 2 ≤ pad) (hi : pad ≤ 64) :
    Numeral (hexPaddedFilter pad n).toList n := by
  rw [Text.pad_eq,Text.paddedHex]
  have h := len16 hn
  split
  · rename_i e
    have len := congrArg List.length (eq_of_beq e)
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate] at len
    omega
  · exact hex_num hn _ (by omega)

private theorem decimal_initial (n : Nat) (hn : 0 < n) :
    ∃ c cs, Nat.toDigits 10 n = c :: cs ∧ c ≠ '0' := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Nat.toDigits_eq_ite (by decide : 1 < 10)]
    split
    · exact ⟨_,_,rfl,by interval_cases n <;> decide⟩
    · obtain ⟨c,cs,e,hc⟩ := ih (n/10) (by omega) (by omega)
      rw [e,List.cons_append]
      exact ⟨_,_,rfl,hc⟩

theorem decimal (hn : n < 2^256) : Numeral (toString n).toList n := by
  have chars := ConstText.toString_chars n
  have len : (toString n).toList.length ≤ 78 := by
    rw [Text.decimal_chars,Nat.length_toDigits_le_iff (by decide) (by decide)]
    exact lt_of_lt_of_le hn (by decide)
  obtain ⟨c,cs,eq,h0⟩ : ∃ c cs, (toString n).toList = c :: cs ∧ (c ≠ '0' ∨ cs = []) := by
    rw [Text.decimal_chars]
    cases n with
    | zero => exact ⟨'0',[],rfl,.inr rfl⟩
    | succ n =>
      obtain ⟨c,cs,e,h⟩ := decimal_initial (n+1) (by omega)
      exact ⟨c,cs,e,.inl h⟩
  have hi := chars c (eq.symm ▸ List.mem_cons_self)
  have val : Source.numeral (toString n).toList = some n := by
    rw [Source.numeral]
    suffices h : Source.readNumber (toString n).toList = some n by
      simp only [h,Option.bind_eq_bind,Option.bind_some,hn,ite_true]
    have all := List.all_eq_true.mpr chars
    have hk : ∀ d ds, (toString n).toList ≠ '0' :: d :: ds := by
      intro d ds h
      obtain ⟨hc,ht⟩ := List.cons.inj (eq.symm.trans h)
      rcases h0 with h0 | rfl
      · exact h0 hc
      · contradiction
    rw [Source.readNumber.eq_def]
    split
    · exact (hk _ _ (by assumption)).elim
    · exact (hk _ _ (by assumption)).elim
    · rename_i h
      rw [eq] at h; contradiction
    · simp only [len,all,decide_true,Bool.and_true,guard_true,Option.bind_eq_bind,
        String.ofList_toList,Parse.decimal_option]
      rfl
  refine ⟨?_,⟨c,cs,eq,hi⟩,val,?_⟩
  · rw [Text.decimal_chars]
    exact valid_chars (by decide) (by decide) _
  · have ht : (toString n).toList.take 2 ≠ ['0','x'] := by
      intro e
      have mem : 'x' ∈ (toString n).toList.take 2 := by rw [e]; decide
      exact Bool.false_ne_true (chars 'x' (List.mem_of_mem_take mem))
    have hl : (toString n).toList ≠ license.toList := by
      intro e
      exact Bool.false_ne_true (chars '/' (by rw [e]; decide))
    simp only [Glyph.ok,←Lex.numeral_eq,val,hn,decide_true,Bool.and_eq_true,beq_iff_eq,
      bne_iff_ne,ite_eq_right ht]
    exact ⟨⟨Text.decimal_chars _,trivial,trivial⟩,hl⟩

#assert_axioms hex [propext, Classical.choice, Quot.sound] native []
#assert_axioms padded [propext, Classical.choice, Quot.sound] native []
#assert_axioms decimal [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
