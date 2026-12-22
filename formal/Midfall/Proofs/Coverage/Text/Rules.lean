import Midfall.Gen.Main
import Midfall.Gen.Printable
import Midfall.Proofs.Coverage.Text.Attr

/-!
# Midfall.Proofs.Coverage.Text.Rules: comments, fixed lines and names pass the text test

## Purpose
The generator's last test reads the text it prints: every comment and every fixed line must be inert
for solc, and every name must be an identifier with no other meaning (`Midfall.Gen.Printable`). The
strings of the builders are literals, or are put together from literals and numbers. This file has
the rules for both. Layer: coverage (SPEC §3).

## Main definitions
* `litProof`: how a simproc settles a test of a literal string.
* `plain`: the pieces from which a comment can be put together.
* `varOk`: a word that can name a variable or a function.
* `noteLit`, `plainLit`, `varLit`: the simprocs, one for each test of a literal.

## Main statements
* `noteOk_plain`, `noteOk_append`: a comment made of plain pieces is inert.
* `plain_nat`, `plain_hexEven`: a number is plain.
* `varOk_iff`: a name that passes `varOk` passes the printer's test.

## Proof strategy
The kernel is slow on the characters of a string literal and fast on a list of characters, and it
sees at once that a literal is `String.ofList` of its characters. So each test has a version on
lists of characters, a theorem about `String.ofList l`, and a simproc that applies the theorem to a
literal. There are about a thousand comments; one costs about two milliseconds this way.

## Assumptions
None.

## Not covered
The names of the constants: `Midfall.Proofs.Coverage.Text.Table`.

## References
SPEC §9 ("Text"), §14; `docs/COVERAGE.md` §3; `Midfall.Gen.Printable`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Lean Meta Simp in
/-- The step of a simproc that proves `P "…" = true`, for a test `P` of a string that is `test` when
    it runs, by the theorem `lem`: its hypothesis is a test of the list of the string's characters,
    which the kernel runs. The kernel is slow on the characters of a string, and fast on a list of
    characters. A string that fails the test is left. -/
def litProof (test : String → Bool) (lem : Name) : Simproc := fun e => do
  let some s := getStringValue? e.appArg! | return .continue
  unless test s do return .continue
  let h := mkApp2 (mkConst lem) (toExpr s.toList) (← mkEqRefl (mkConst ``true))
  return .done { expr := mkConst ``true, proof? := h }

open Midfall.Gen Midfall.Ir Midfall.Spec.Text

/-! ### Comments and fixed lines -/

/-- A character that ends no line and starts no tag: not `@`. -/
def plainChar (c : Char) : Bool :=
  let n := c.toNat
  Nat.ble 14 n && !Nat.beq n 0x40 && !Nat.beq n 0x85 && !Nat.beq n 0x2028 && !Nat.beq n 0x2029

/-- All characters of the string are plain. Such pieces can be put together in a comment. -/
def plain (s : String) : Bool := s.toList.all plainChar

/-- The codes of the characters that are not plain. -/
theorem plainChar_iff (c : Char) : plainChar c = true ↔ 14 ≤ c.toNat ∧ c.toNat ≠ 0x40 ∧
    c.toNat ≠ 0x85 ∧ c.toNat ≠ 0x2028 ∧ c.toNat ≠ 0x2029 := by
  simp [plainChar, Nat.ble_eq, ← Bool.not_eq_true, Nat.beq_eq, and_assoc]

/-- A plain character ends no line. -/
theorem isLineEnd_plain {c : Char} (h : plainChar c = true) : isLineEnd c = false := by
  rw [plainChar_iff] at h
  simp only [isLineEnd, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne]
  omega

/-- A tag is in the second of two pieces, if the first is plain. -/
theorem isInert_append {a b : List Char} (ha : a.all plainChar = true) :
    isInert (a ++ b) = isInert b := by
  induction a with
  | nil => rfl
  | cons c a ih =>
      simp only [List.all_cons, Bool.and_eq_true] at ha
      have hc : c ≠ '@' := by rintro rfl; exact absurd ha.1 (by decide)
      have : ("@solidity".toList <:+: c :: (a ++ b)) ↔ "@solidity".toList <:+: a ++ b := by
        rw [List.infix_cons_iff]
        refine ⟨fun h => h.resolve_left fun hp => hc ?_, .inr⟩
        obtain ⟨t, ht⟩ := hp
        exact (List.cons.inj ht).1.symm
      rw [← ih ha.2]
      simp only [isInert, List.cons_append, List.any_cons, isLineEnd_plain ha.1, Bool.false_or,
        this]

/-- A plain comment tells solc nothing. -/
theorem noteOk_plain {s : String} (h : plain s = true) : noteOk s = true := by
  have := isInert_append (b := []) h
  rw [List.append_nil] at this
  rw [noteOk, this]; decide

/-- A line that may have tags, such as `@param`, but none that starts with `@s`. -/
def tagsOk : List Char → Bool
  | [] => true
  | c :: cs => (plainChar c || (Nat.beq c.toNat 0x40 && !cs.head?.any (Nat.beq ·.toNat 0x73))) &&
      tagsOk cs

/-- Such a line is inert: solc's tag is `@solidity`. -/
theorem isInert_tags : ∀ {l : List Char}, tagsOk l = true → isInert l = true
  | [], _ => by decide
  | c :: cs, h => by
      simp only [tagsOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hc | ⟨hc, hs⟩, h⟩ := h
      · exact (isInert_append (a := [c]) (b := cs) (by simp [hc])).trans (isInert_tags h)
      · have ih := isInert_tags h
        have hc : c.toNat = 0x40 := Nat.eq_of_beq_eq_true hc
        simp only [isInert, List.any_cons, Bool.and_eq_true, Bool.not_eq_true',
          Bool.or_eq_false_iff, decide_eq_false_iff_not] at ih ⊢
        refine ⟨⟨by simp [isLineEnd, hc], ih.1⟩, fun hi => ?_⟩
        rcases List.infix_cons_iff.1 hi with ⟨t, ht⟩ | hi
        · have := (List.cons.inj ht).2
          rw [← this] at hs
          exact absurd hs (by simp +decide)
        · exact ih.2 hi

/-- A literal piece: the kernel looks at its characters. -/
theorem plain_lit {l : List Char} (h : l.all plainChar = true) :
    plain (String.ofList l) = true := by
  rwa [plain, String.toList_ofList]
/-- A literal comment or line. -/
theorem noteOk_lit {l : List Char} (h : tagsOk l = true) : noteOk (String.ofList l) = true := by
  rw [noteOk, String.toList_ofList]; exact isInert_tags h

/-- `noteOk "…"` is true, if it is. -/
simproc_decl noteLit (noteOk _) := litProof (fun s => tagsOk s.toList) ``noteOk_lit
/-- `plain "…"` is true, if it is. -/
simproc_decl plainLit (plain _) := litProof plain ``plain_lit

/-- Two plain pieces make a plain one. -/
@[text_ok] theorem plain_append (a b : String) : plain (a ++ b) = (plain a && plain b) := by
  simp [plain, String.toList_append]

/-- In an interpolated string the literal pieces are themselves. -/
@[text_ok] theorem toString_string (s : String) : toString s = s := rfl

/-- A digit is plain. -/
theorem plain_digit {c : Char} (h : c.isDigit = true) : plainChar c = true := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at h
  have h1 : 48 ≤ c.toNat := h.1
  have h2 : c.toNat ≤ 57 := h.2
  rw [plainChar_iff]
  omega

/-- A number in decimal is plain. -/
@[text_ok] theorem plain_nat (n : Nat) : plain (toString n) = true := by
  rw [plain, toList_toString, List.all_eq_true]
  exact fun c hc => plain_digit (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)

/-- Hexadecimal digits are plain. -/
@[text_ok] theorem plain_hexDigits (n : Nat) :
    plain (String.ofList (Nat.toDigits 16 n)) = true := by
  rw [plain, String.toList_ofList]
  induction n using Nat.strongRecOn with
  | ind n ih =>
      have hd : ∀ d < 16, plainChar (Nat.digitChar d) = true := by decide
      rw [Nat.toDigits_eq_ite (by decide)]
      split
      · simp [hd n ‹_›]
      · rw [List.all_append, ih _ (by omega)]
        simp [hd (n % 16) (Nat.mod_lt _ (by decide))]

/-- A number as the printer writes an address. -/
@[text_ok] theorem plain_hexEven (n : Nat) : plain (NumFmt.show n .hexEven) = true := by
  have h : plain (hexDigits n) = true := by
    unfold hexDigits; split
    · rfl
    · exact plain_hexDigits n
  simp only [NumFmt.show, plain_append]
  split
  · decide
  · split
    · rw [plain_append, h]; decide
    · rw [h]; decide

/-- Spaces are plain. -/
@[text_ok] theorem plain_sp (k : Nat) : plain (sp k) = true := by
  rw [plain, sp, String.toList_ofList, List.all_replicate]
  simp +decide

/-- A comment made of two pieces, both plain. -/
@[text_ok] theorem noteOk_append {a b : String} (ha : plain a = true) (hb : plain b = true) :
    noteOk (a ++ b) = true := noteOk_plain (by rw [plain_append, ha, hb]; rfl)

/-- A line that starts with a plain piece: its tags are in the rest. -/
theorem noteOk_pre {a b : String} (h : plain a = true) : noteOk (a ++ b) = noteOk b := by
  rw [noteOk, String.toList_append, isInert_append h, noteOk]

/-- A line indented: its tags are in the rest. -/
@[text_ok] theorem noteOk_sp (k : Nat) (s : String) : noteOk (sp k ++ s) = noteOk s :=
  noteOk_pre (plain_sp k)

/-! ### Names -/

/-- **A word that can name a variable**: letters, digits and `_`, the first a small letter, and with
    no meaning in Yul. No word of Yul has a `_`, so the long comparison is for short names only. No
    constant of the contract starts with a small letter (`Table.lean`). -/
def varWord (l : List Char) : Bool :=
  l.head?.any Char.isLower && l.all (fun c => c.isAlphanum || c == '_') &&
    (l.contains '_' || nameOk (asmTable []) (String.ofList l))

/-- `varWord`, of a string. -/
def varOk (x : String) : Bool := varWord x.toList

/-- A literal name. -/
theorem varOk_lit {l : List Char} (h : varWord l = true) : varOk (String.ofList l) = true := by
  rwa [varOk, String.toList_ofList]

/-- `varOk "…"` is true, if it is. -/
simproc_decl varLit (varOk _) := litProof varOk ``varOk_lit

/-- No word of Yul has a `_`. -/
theorem reserved_plain {x : String} (h : isReserved x = true) : '_' ∉ x.toList := by
  rw [isReserved, Bool.or_eq_true] at h
  rcases h with h | h
  · revert x; simp only [List.contains_iff_mem]; decide
  · unfold YulSemantics.EVM.parse at h
    split at h <;> first | decide | exact absurd h (by simp)

/-- Every word of Yul starts with a small letter. -/
theorem reserved_lower {x : String} (h : isReserved x = true) :
    x.toList.head?.any Char.isLower = true := by
  rw [isReserved, Bool.or_eq_true] at h
  rcases h with h | h
  · revert x; simp only [List.contains_iff_mem]; decide
  · unfold YulSemantics.EVM.parse at h
    split at h <;> first | decide | exact absurd h (by simp)

/-- **A name that passes** is accepted by the printer's test, with no constant declared, and starts
    with a small letter. -/
theorem varOk_iff {x : String} (h : varOk x = true) :
    x.toList.head?.any Char.isLower = true ∧ nameOk (asmTable []) x = true := by
  simp only [varOk, varWord, Bool.and_eq_true, Bool.or_eq_true, String.ofList_toList,
    List.contains_iff_mem] at h
  obtain ⟨⟨h1, h2⟩, h3 | h3⟩ := h
  · refine ⟨h1, ?_⟩
    have hr : isReserved x = false := by
      cases hr : isReserved x with
      | false => rfl
      | true => exact absurd h3 (reserved_plain hr)
    have hw : ∀ s : String, '_' ∉ s.toList → (x == s) = false := by
      rintro s hs; rw [beq_eq_false_iff_ne]; rintro rfl; exact hs h3
    simp only [nameOk, asmTable, List.lookup, hw "true" (by decide), hw "false" (by decide), hr,
      Bool.not_false, Option.isNone_none, Bool.and_true]
    cases hx : x.toList with
    | nil => simp [hx] at h1
    | cons c cs =>
        rw [hx] at h1 h2
        simp only [List.head?_cons, Option.any_some] at h1
        simp only [solIdent, hx, Bool.and_eq_true]
        refine ⟨by simp [Char.isAlpha, h1], List.all_eq_true.2 fun d hd => ?_⟩
        have := List.all_eq_true.1 h2 d (List.mem_cons_of_mem _ hd)
        simp only [Char.isAlphanum, Bool.or_eq_true] at this ⊢
        tauto
  · exact ⟨h1, h3⟩

/-! ### Names with a number -/

/-- The characters that a name can go on with. -/
def wordOk (x : String) : Bool := x.toList.all fun c => c.isAlphanum || c == '_'
/-- The first part of a name: it starts with a small letter and has a `_`. -/
def preWord (l : List Char) : Bool :=
  l.head?.any Char.isLower && l.all (fun c => c.isAlphanum || c == '_') && l.contains '_'
/-- `preWord`, of a string. -/
def preOk (x : String) : Bool := preWord x.toList

/-- A literal piece of a name. -/
theorem wordOk_lit {l : List Char} (h : l.all (fun c => c.isAlphanum || c == '_') = true) :
    wordOk (String.ofList l) = true := by rwa [wordOk, String.toList_ofList]
/-- A literal first part of a name. -/
theorem preOk_lit {l : List Char} (h : preWord l = true) : preOk (String.ofList l) = true := by
  rwa [preOk, String.toList_ofList]
/-- `wordOk "…"` is true, if it is. -/
simproc_decl wordLit (wordOk _) := litProof wordOk ``wordOk_lit
/-- `preOk "…"` is true, if it is. -/
simproc_decl preLit (preOk _) := litProof preOk ``preOk_lit

/-- The digits of a number can be in a name. -/
@[text_ok] theorem wordOk_nat (n : Nat) : wordOk (toString n) = true := by
  rw [wordOk, toList_toString, List.all_eq_true]
  intro c hc
  simp [Char.isAlphanum, Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc]
/-- Two pieces of a name make a piece of a name. -/
@[text_ok] theorem wordOk_append (a b : String) : wordOk (a ++ b) = (wordOk a && wordOk b) := by
  simp [wordOk, String.toList_append]
/-- A first part and a piece make a first part. -/
@[text_ok] theorem preOk_append {a b : String} (ha : preOk a = true) (hb : wordOk b = true) :
    preOk (a ++ b) = true := by
  simp only [preOk, preWord, wordOk, Bool.and_eq_true, List.contains_iff_mem,
    String.toList_append, List.all_append, List.mem_append] at ha hb ⊢
  refine ⟨⟨?_, ha.1.2, hb⟩, .inl ha.2⟩
  cases h : a.toList with
  | nil => simp [h] at ha
  | cons c cs => simpa [h] using ha.1.1
/-- A first part is a name. -/
theorem varOk_of_pre {x : String} (h : preOk x = true) : varOk x = true := by
  simp only [preOk, preWord, Bool.and_eq_true] at h
  simp only [varOk, varWord, h.1.1, h.1.2, h.2, Bool.true_or, Bool.and_self]
/-- **A name made of pieces**, such as `fixed_scalar_12`. -/
@[text_ok] theorem varOk_append {a b : String} (ha : preOk a = true) (hb : wordOk b = true) :
    varOk (a ++ b) = true := varOk_of_pre (preOk_append ha hb)

end Midfall.Proofs.Coverage.Text
