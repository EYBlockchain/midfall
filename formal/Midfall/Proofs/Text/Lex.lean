import Midfall.Gen.Printable

/-!
# Midfall.Proofs.Text.Lex: the reader's tokens of a line that is put together

## Purpose
The printer builds a line from pieces: names, numbers, signs, spaces. This file proves what the
reader's `lex` (`Midfall.Spec.Text`) does with such a line: the tokens of two pieces are those
of the first, then those of the second, when one of them has a space or a sign at the junction; and
each piece the printer writes, a name or a number in any format, is one token with the right value.
Layer 6 (`Proofs`) of SPEC §5.3.

## Main definitions
* `Starts`, `Ends`: a piece has no word character at its start, at its end.

## Main statements
* `lex_append`: tokens of two pieces.
* `lex_chars`: which characters a line with tokens has; so it has no slash and no line end.
* `lex_ident`: an identifier is one token. `lex_dec`, `lex_hex`: so is a number.

## Proof strategy
`lex_word` and `lex_sep` say what one character does: a word character goes to the word begun
before; any other ends that word. `lex_append` is then an induction on the first piece along the
cases of `lex`. For numbers, `readDigits` reads the digits of `Nat.toDigits` from the left
(`readDigits_append`), so by strong induction on the number the last digit is added to ten or
sixteen times the rest (`readDigits_toDigits`).

## Assumptions
None.

## References
SPEC §9, "Text to tree"; PLAN §3 decisions 59 and 75; `docs/SKELETON.md` §10.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Text
open Midfall.Spec.Text Midfall.Gen
open Tok (ident punct)
variable {T : Table}

/-- A word character is added to the word begun before. -/
theorem lex_word {w cs : List Char} {c : Char} (h : isWordChar c = true) :
    lex T w (c :: cs) = lex T (w ++ [c]) cs := by
  rw [lex.eq_4]
  · simp [h]
  · rintro cs' rfl; exact absurd h (by decide)
  · rintro cs' rfl; exact absurd h (by decide)




/-- No word, no token. -/
theorem wordTok_nil : wordTok T [] = some [] := rfl

/-- `lex` at a character that is no word character: the word before it ends there. -/
theorem lex_sep {w cs : List Char} {c : Char} (h : isWordChar c = false) :
    lex T w (c :: cs) = (wordTok T w).bind fun ts => (lex T [] (c :: cs)).map (ts ++ ·) := by
  generalize hl : c :: cs = l
  fun_cases lex T w l with
  | case1 => simp at hl
  | case2 cs => rw [lex.eq_2]; cases wordTok T w <;> cases lex T [] cs <;> simp [wordTok_nil]
  | case3 cs => rw [lex.eq_3]; cases wordTok T w <;> cases lex T [] cs <;> simp [wordTok_nil]
  | case4 => simp_all
  | case5 cs h1 h2 h3 =>
      rw [lex.eq_4 _ _ _ _ h1 h2]
      cases wordTok T w <;> cases lex T [] cs <;> simp [wordTok_nil, isWordChar]
  | case6 c cs h1 h2 h3 h4 h5 =>
      rw [lex.eq_4 _ _ _ _ h1 h2]
      cases wordTok T w <;> cases lex T [] cs <;> simp [wordTok_nil, h3, h4, h5]
  | case7 c cs h1 h2 h3 h4 h5 =>
      rw [lex.eq_4 _ _ _ _ h1 h2]; cases wordTok T w <;> simp [h3, h4, h5]

/-- The line starts with a character that is no word character, or is empty. -/
def Starts (b : List Char) : Prop := ∀ c ∈ b.head?, isWordChar c = false
/-- The line ends with such a character, or is empty. -/
def Ends (a : List Char) : Prop := ∀ c ∈ a.getLast?, isWordChar c = false

/-- The end of a line that ends with no word character does so too. -/
theorem Ends.tail {w a : List Char} (h : Ends (w ++ a)) : Ends a := by
  intro c hc; exact h c (by simp_all [List.getLast?_append])

/-- **Tokens of a line put together**: `a`, then `b`, where one of the two has no word character at
    the junction. `w` is the word begun before `a`. -/
theorem lex_append {w a b : List Char} {ts us : List Tok} (ha : lex T w a = some ts)
    (hb : lex T [] b = some us) (hw : ∀ c ∈ w, isWordChar c = true)
    (h : Starts b ∨ Ends (w ++ a)) : lex T w (a ++ b) = some (ts ++ us) := by
  fun_induction lex T w a generalizing ts with
  | case1 w =>
      rcases h with h | h
      · cases b with
        | nil =>
            obtain rfl : [] = us := by
              rw [lex.eq_1, wordTok_nil] at hb; exact Option.some.inj hb
            rw [List.append_nil, List.append_nil, lex.eq_1]; exact ha
        | cons c b => rw [List.nil_append, lex_sep (h c rfl), ha, hb]; rfl
      · obtain rfl : w = [] := by
          rcases List.eq_nil_or_concat w with h' | ⟨w, c, rfl⟩
          · exact h'
          · exact absurd (hw c (by simp)) (by simp [h c (by simp)])
        cases ha; simpa using hb
  | case2 w cs ih | case3 w cs ih =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at ha
      obtain ⟨t₁, h₁, t₂, h₂, rfl⟩ := ha
      have := ih h₂ (by simp) (h.imp_right fun h => (h.tail).tail (w := [_, _]))
      simp [lex, h₁, this]
  | case4 w c cs h1 h2 h3 ih =>
      rw [List.cons_append, lex_word h3]
      exact ih ha (by simpa [or_imp, forall_and] using ⟨hw, h3⟩) (by simpa using h)
  | case5 w cs h1 h2 h3 ih =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at ha
      obtain ⟨t₁, h₁, t₂, h₂, rfl⟩ := ha
      have := ih h₂ (by simp) (h.imp_right fun h => (h.tail).tail (w := [_]))
      rw [List.cons_append, lex.eq_4 _ _ _ _ (by simp) (by simp)]
      simp [h₁, this, h3]
  | case6 w c cs h1 h2 h3 h4 h5 ih =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at ha
      obtain ⟨t₁, h₁, t₂, h₂, rfl⟩ := ha
      have := ih h₂ (by simp) (h.imp_right fun h => (h.tail).tail (w := [_]))
      rw [List.cons_append, lex.eq_4 _ _ _ _ (by rintro _ rfl; simp at h5)
        (by rintro _ rfl; simp at h5)]
      simp [h₁, this, h3, h4, h5]
  | case7 => simp at ha

/-- The characters of a line that has tokens: none is a slash or ends a line. -/
theorem lex_chars {w a : List Char} {ts : List Tok} (ha : lex T w a = some ts) :
    ∀ c ∈ a, isWordChar c = true ∨ c ∈ [' ', '(', ')', '{', '}', ',', '=', ';', ':', '-', '>'] := by
  fun_induction lex T w a generalizing ts with
  | case1 => simp
  | case2 w cs ih | case3 w cs ih | case5 w cs h1 h2 h3 ih | case6 w c cs h1 h2 h3 h4 h5 ih =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at ha
      obtain ⟨t₁, h₁, t₂, h₂, rfl⟩ := ha
      have := ih h₂
      first | (rcases (by simpa using h5) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simpa using this) | simpa using this
  | case4 w c cs h1 h2 h3 ih => simp_all
  | case7 => simp at ha

/-- A line of word characters is one word. -/
theorem lex_words {w a : List Char} (h : ∀ c ∈ a, isWordChar c = true) :
    lex T w a = wordTok T (w ++ a) := by
  induction a generalizing w with
  | nil => simp [lex.eq_1]
  | cons c a ih => rw [lex_word (h c (by simp)), ih (fun d hd => h d (by simp [hd]))]; simp

/-- Spaces before a line change nothing. -/
theorem lex_spaces (k : Nat) (a : List Char) :
    lex T [] (List.replicate k ' ' ++ a) = lex T [] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append, lex.eq_4 _ _ _ _ (by simp) (by simp), ih]
      cases lex T [] a <;> simp [isWordChar, wordTok_nil]

/-! ### Names -/

/-- An identifier is made of word characters, and does not start with a digit. -/
theorem solIdent_cases {x : String} (h : solIdent x = true) :
    ∃ c cs, x.toList = c :: cs ∧ c.isDigit = false ∧ ∀ d ∈ c :: cs, isWordChar d = true := by
  unfold solIdent at h
  split at h
  · cases h
  · next c cs hx =>
      refine ⟨c, cs, hx, ?_, ?_⟩ <;>
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at h
      · rcases h.1 with (h | rfl) | rfl
        · rw [← Bool.not_eq_true]; intro h'
          simp only [Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit, ge_iff_le,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le,
            Char.reduceVal, UInt32.reduceToNat] at h h'
          omega
        · rfl
        · rfl
      · intro d hd
        simp only [isWordChar, Char.isAlphanum, Bool.or_eq_true, beq_iff_eq]
        rcases List.mem_cons.1 hd with rfl | hd
        · tauto
        · have := h.2 d hd; tauto

/-- **An identifier is one token**: its value when it is a constant's name, itself otherwise. -/
theorem lex_ident {x : String} (h : solIdent x = true) :
    lex T [] x.toList = some [match T.lookup x with | some n => .num n | none => .ident x] := by
  obtain ⟨c, cs, hx, hd, hw⟩ := solIdent_cases h
  rw [hx, lex_words hw, List.nil_append, wordTok, ite_eq_right (by simp [hd]), ← hx,
    String.ofList_toList]
  cases T.lookup x <;> rfl

/-! ### Numbers -/

/-- The value of a digit. -/
theorem readDigits_digitChar {b n d : Nat} {cs : List Char} (hd : d < b) (hb : b ≤ 16) :
    readDigits b n (d.digitChar :: cs) = readDigits b (b * n + d) cs := by
  have key : ∀ d < 16, ∀ b, (if d.digitChar.isDigit then d.digitChar.toNat - '0'.toNat
      else if 'a' ≤ d.digitChar ∧ d.digitChar ≤ 'f' then d.digitChar.toNat - 'a'.toNat + 10
      else b) = d := by
    intro d hd b
    interval_cases d <;> rfl
  rw [readDigits]
  simp only [key d (by omega) b, hd, ite_true]

/-- Digits in two parts. -/
theorem readDigits_append {b n : Nat} {xs ys : List Char} :
    readDigits b n (xs ++ ys) = (readDigits b n xs).bind fun m => readDigits b m ys := by
  induction xs generalizing n with
  | nil => rfl
  | cons c xs ih => simp only [List.cons_append, readDigits, ih]; split_ifs <;> rfl

/-- **The digits of a number read back as the number.** -/
theorem readDigits_toDigits {b : Nat} (hb : 1 < b) (hb' : b ≤ 16) (c : Nat) :
    readDigits b 0 (Nat.toDigits b c) = some c := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
      rw [Nat.toDigits_eq_ite hb]
      split
      · next h => rw [readDigits_digitChar h hb']; simp [readDigits]
      · next h =>
          have h2 := Nat.div_lt_self (by omega : 0 < c) hb
          rw [readDigits_append, ih _ h2, Option.bind_some,
            readDigits_digitChar (Nat.mod_lt _ (by omega)) hb', readDigits, Nat.div_add_mod]

/-- Zeros in front do not count. -/
theorem readDigits_zeros {b : Nat} (hb : 1 < b) (hb' : b ≤ 16) (k : Nat) (cs : List Char) :
    readDigits b 0 (List.replicate k '0' ++ cs) = readDigits b 0 cs := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have := readDigits_digitChar (n := 0) (cs := List.replicate k '0' ++ cs)
        (by omega : 0 < b) hb'
      rw [List.replicate_succ, List.cons_append]
      rw [Nat.mul_zero, Nat.zero_add, ih] at this; exact this

/-- The digits of a number are word characters, and those of base 10 are digits. -/
theorem toDigits_chars {b : Nat} (hb : 1 < b) (hb' : b ≤ 16) (n : Nat) :
    ∀ c ∈ Nat.toDigits b n, isWordChar c = true ∧ (b = 10 → c.isDigit = true) := by
  have key : ∀ d < 16, isWordChar d.digitChar = true ∧ (d < 10 → d.digitChar.isDigit = true) := by
    intro d hd; interval_cases d <;> decide
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rw [Nat.toDigits_eq_ite hb]
      split
      · next h =>
          intro c hc; obtain rfl := List.mem_singleton.1 hc
          exact ⟨(key n (by omega)).1, fun h10 => (key n (by omega)).2 (by omega)⟩
      · next h =>
          intro c hc
          rcases List.mem_append.1 hc with hc | hc
          · exact ih _ (Nat.div_lt_self (by omega) hb) c hc
          · obtain rfl := List.mem_singleton.1 hc
            have := Nat.mod_lt n (by omega : b > 0)
            exact ⟨(key _ (by omega)).1, fun h10 => (key _ (by omega)).2 (by omega)⟩

/-- The first digit of a number other than 0 is not 0. -/
theorem toDigits_head {n : Nat} (hn : n ≠ 0) : ∃ c cs, Nat.toDigits 10 n = c :: cs ∧ c ≠ '0' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rw [Nat.toDigits_eq_ite (by omega)]
      split
      · next h => exact ⟨_, _, rfl, by interval_cases n <;> simp_all⟩
      · next h =>
          obtain ⟨c, cs, h1, h2⟩ := ih (n / 10) (by omega) (by omega)
          exact ⟨c, _, by rw [h1]; rfl, h2⟩

/-- A decimal number is one token. -/
theorem lex_dec (n : Nat) : lex T [] (toString n).toList = some [.num n] := by
  have hc := toDigits_chars (b := 10) (by omega) (by omega) n
  have : (toString n).toList = Nat.toDigits 10 n := by
    rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  rw [this, lex_words fun c h => (hc c h).1, List.nil_append]
  by_cases hn : n = 0
  · subst hn; rfl
  · obtain ⟨c, cs, h, h0⟩ := toDigits_head hn
    have hr : readNum (c :: cs) = readDigits 10 0 (c :: cs) := by
      rw [readNum.eq_4] <;> simp [h0]
    rw [h, wordTok, ite_eq_left ((hc c (by simp [h])).2 rfl), hr, ← h,
      readDigits_toDigits (by omega) (by omega)]
    rfl

/-- The hexadecimal digits of a number, with `k` zeros in front, are one token, unless there is
    none. -/
theorem lex_hex {k n : Nat} (h : k ≠ 0 ∨ n ≠ 0) :
    lex T [] ('0' :: 'x' :: (List.replicate k '0' ++ (hexDigits n).toList)) = some [.num n] := by
  have hd : readDigits 16 0 (hexDigits n).toList = some n := by
    unfold hexDigits
    split
    · next h => subst h; rfl
    · rw [String.toList_ofList, readDigits_toDigits (by omega) (by omega)]
  have hw : ∀ c ∈ (hexDigits n).toList, isWordChar c = true := by
    unfold hexDigits
    split
    · simp
    · rw [String.toList_ofList]
      exact fun c hc => (toDigits_chars (b := 16) (by omega) (by omega) n c hc).1
  rw [lex_words, List.nil_append, wordTok, ite_eq_left (by decide)]
  · have hne : ∃ c cs, List.replicate k '0' ++ (hexDigits n).toList = c :: cs := by
      apply List.exists_cons_of_ne_nil
      unfold hexDigits
      rcases h with h | h <;> simp [h]
    obtain ⟨c, cs, hcs⟩ := hne
    rw [hcs, readNum.eq_2, ← hcs, readDigits_zeros (by omega) (by omega), hd]
    · rfl
  · intro c hc
    simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hc
    rcases hc with rfl | rfl | ⟨-, rfl⟩ | hc
    · rfl
    · rfl
    · rfl
    · exact hw c hc

end Midfall.Proofs.Text
