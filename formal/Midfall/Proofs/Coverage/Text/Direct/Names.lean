import Midfall.Gen.Plan.Direct.Constants
import Midfall.Proofs.Coverage.Text.Table
import Midfall.Proofs.Quotient.Lines
import Midfall.Proofs.Text.Lex

/-!
# Midfall.Proofs.Coverage.Text.Direct.Names: the names of the direct quotient tell what they name

## Purpose
The verifier with a direct quotient declares a Solidity constant for each evaluation, vector, table
and scalar that its functions read. The names are made from numbers: `EV_A3_NEXT`,
`LIMBS_A0_A3_PREV`, `T_G2_A0_A3_X_A4_A7`, `QC_5`. Two constants with one name would be an error in
Solidity. This file proves that a name can be read back: it gives the columns, the rotation and the
number that it was made from. Layer: coverage (SPEC §3).

## Main definitions
* `Stop`, `After`: what can follow a number, and what can follow a rotation.
* `family`: the kind of a name, from its first letters; 0 for all names of the other sections.

## Main statements
* `peel_digits`, `peel_rot`, `peel_cols`: the first piece of a name is known from the characters.
* `readName_inj`, `tableName_inj`, `bucketName_inj`, `vecName_inj`, `runName_inj`, `constName_inj`:
  a name of each kind belongs to one thing.

## Proof strategy
A name is a list of characters: fixed letters, numbers in decimal, and rotations. The digits of a
number end where the next piece starts, since no piece starts with a digit. A rotation is `_NEXT` or
`_PREV` with or without a number; what follows it in a name starts with `_X` or `_` and a digit. So
the pieces come off one by one.

## Assumptions
None. The theorems on vectors need vectors with at least one column: `A0_A0` would also be the name
of a vector without columns that starts at column 0.

## Not covered
That the program's lists have no element twice: `Midfall.Proofs.Coverage.Text.Direct.Program`.

## References
PLAN §3, decision 107; ADR 0009; SPEC §9 ("Text"); Rust `direct/layout.rs` (`name_objects`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text.Direct
open Midfall.Ir Midfall.Halo2 Midfall.Gen.Direct Midfall.Gen.Quotient Midfall.Proofs.Quotient

/-! ### Numbers -/

/-- The characters do not start with a digit. -/
def Stop (s : List Char) : Prop := s.takeWhile Char.isDigit = []

/-- The digits of a number are digits. -/
theorem digit_of_mem {n : Nat} {c : Char} (h : c ∈ Nat.toDigits 10 n) : c.isDigit = true :=
  Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

/-- **A number comes off**: its digits end where something else starts. -/
theorem peel_digits {i j : Nat} {s t : List Char} (hs : Stop s) (ht : Stop t)
    (h : Nat.toDigits 10 i ++ s = Nat.toDigits 10 j ++ t) : i = j ∧ s = t := by
  have h1 := congrArg (List.takeWhile Char.isDigit) h
  rw [List.takeWhile_append_of_pos fun c => digit_of_mem,
    List.takeWhile_append_of_pos fun c => digit_of_mem, hs, ht, List.append_nil,
    List.append_nil] at h1
  obtain rfl := toDigits_inj h1
  exact ⟨rfl, List.append_cancel_left h⟩

/-- The first digit of a number. -/
theorem digits_cons (n : Nat) : ∃ c t, Nat.toDigits 10 n = c :: t ∧ c.isDigit = true := by
  cases h : Nat.toDigits 10 n with
  | nil => exact absurd h Nat.toDigits_ne_nil
  | cons c t => exact ⟨c, t, rfl, digit_of_mem (by rw [h]; simp)⟩

/-- Hexadecimal numerals are injective. -/
theorem toDigits16_inj {i j : Nat} (h : Nat.toDigits 16 i = Nat.toDigits 16 j) : i = j := by
  have hi := Midfall.Proofs.Text.readDigits_toDigits (b := 16) (by decide) (by decide) i
  have hj := Midfall.Proofs.Text.readDigits_toDigits (b := 16) (by decide) (by decide) j
  rw [h] at hi
  exact Option.some.inj (hi.symm.trans hj)

/-! ### Rotations -/

/-- What can follow a rotation: nothing, or `_` and a character that is not `N` or `P`. -/
def After (s : List Char) : Prop := s = [] ∨ ∃ c t, s = '_' :: c :: t ∧ c ≠ 'N' ∧ c ≠ 'P'

/-- Nothing follows. -/
theorem After.nil : After [] := .inl rfl

/-- A number follows. -/
theorem After.digits (n : Nat) : After ('_' :: Nat.toDigits 10 n) := by
  obtain ⟨c, t, h, hc⟩ := digits_cons n
  refine .inr ⟨c, t, by rw [h], ?_, ?_⟩ <;> rintro rfl <;> exact absurd hc (by decide)

/-- It does not start with a digit. -/
theorem After.stop {s : List Char} (h : After s) : Stop s := by
  rcases h with rfl | ⟨c, t, rfl, -⟩ <;> rfl

/-- **The five forms of a rotation's name.** -/
theorem rot_cases (r : Int) :
    (r = 0 ∧ (rotSuffix r).toList = []) ∨
    (r = 1 ∧ (rotSuffix r).toList = ['_', 'N', 'E', 'X', 'T']) ∨
    (r = -1 ∧ (rotSuffix r).toList = ['_', 'P', 'R', 'E', 'V']) ∨
    (∃ n : Nat, r = n ∧
      (rotSuffix r).toList = '_' :: 'N' :: 'E' :: 'X' :: 'T' :: Nat.toDigits 10 n) ∨
    ∃ n : Nat, r = -n ∧
      (rotSuffix r).toList = '_' :: 'P' :: 'R' :: 'E' :: 'V' :: Nat.toDigits 10 n := by
  unfold rotSuffix
  split
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · rename_i n _ _
    exact .inr (.inr (.inr (.inl ⟨n, rfl, by simp [String.toList_append, toString_string]⟩)))
  · rename_i n _
    exact .inr (.inr (.inr (.inr ⟨n + 1, by simp [Int.negSucc_eq], by
      simp [String.toList_append, toString_string]⟩)))

/-- A rotation's name does not start with a digit. -/
theorem rot_stop (r : Int) {s : List Char} (hs : After s) : Stop ((rotSuffix r).toList ++ s) := by
  rcases rot_cases r with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨n, -, h⟩ | ⟨n, -, h⟩ <;> rw [h]
  · exact hs.stop
  all_goals rfl

/-- **A rotation comes off.** -/
theorem peel_rot {a b : Int} {s t : List Char} (hs : After s) (ht : After t)
    (h : (rotSuffix a).toList ++ s = (rotSuffix b).toList ++ t) : a = b ∧ s = t := by
  -- Strategy: both rotations have one of five forms. Where the forms differ in a letter there is
  -- nothing to show; `_NEXT` against `_NEXT` and a number is excluded by what can follow.
  have no : ∀ {n : Nat} {u v : List Char}, After u → u ≠ Nat.toDigits 10 n ++ v := by
    rintro n u v hu rfl
    obtain ⟨c, t, h, hc⟩ := digits_cons n
    rcases hu with hu | ⟨d, t', hu, -⟩
    · simp [h] at hu
    · rw [h, List.cons_append, List.cons.injEq] at hu
      rw [hu.1] at hc; exact absurd hc (by decide)
  have bad : ∀ {u v : List Char} {c : Char}, After u → c = 'N' ∨ c = 'P' → u ≠ '_' :: c :: v := by
    rintro u v c hu hc rfl
    rcases hu with hu | ⟨d, t', hu, h1, h2⟩
    · cases hu
    · simp only [List.cons.injEq, true_and] at hu
      rcases hc with rfl | rfl
      · exact h1 hu.1.symm
      · exact h2 hu.1.symm
  rcases rot_cases a with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨n, rfl, ha⟩ | ⟨n, rfl, ha⟩ <;>
  rcases rot_cases b with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨k, rfl, hb⟩ | ⟨k, rfl, hb⟩ <;>
  simp only [ha, hb, List.cons_append, List.nil_append, List.cons.injEq, true_and, Char.reduceEq,
    false_and, and_false] at h <;>
  first
  | exact ⟨rfl, h⟩
  | exact absurd h (bad hs (by simp))
  | exact absurd h.symm (bad ht (by simp))
  | exact absurd h (no hs)
  | exact absurd h.symm (no ht)
  | (obtain ⟨rfl, h'⟩ := peel_digits hs.stop ht.stop h; exact ⟨rfl, h'⟩)

/-! ### Columns -/

section
variable {F : Type}

/-- The characters of the columns in a name. -/
theorem colsName_toList (v : Limbs F) : (colsName v).toList =
    'A' :: (Nat.toDigits 10 v.first ++ '_' :: 'A' ::
      (Nat.toDigits 10 (v.first + v.len - 1) ++ (rotSuffix v.rot).toList)) := by
  simp [colsName, String.toList_append, toString_string]

/-- **The columns and the rotation of a vector come off.** -/
theorem peel_cols {v w : Limbs F} (hv : 0 < v.len) (hw : 0 < w.len) {s t : List Char}
    (hs : After s) (ht : After t) (h : (colsName v).toList ++ s = (colsName w).toList ++ t) :
    v.base = w.base ∧ s = t := by
  simp only [colsName_toList, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
  obtain ⟨h1, h⟩ := peel_digits (s := '_' :: _) (t := '_' :: _) (by rfl) (by rfl) h
  simp only [List.cons.injEq, true_and] at h
  obtain ⟨h2, h⟩ := peel_digits (rot_stop _ hs) (rot_stop _ ht) h
  obtain ⟨h3, h⟩ := peel_rot hs ht h
  refine ⟨?_, h⟩
  have : v.len = w.len := by omega
  simp only [Limbs.base, h1, h3, this]

/-- A vector without shift is its own base. -/
theorem base_of_none {v : Limbs F} (h : v.shift = none) : v.base = v := by
  cases v; cases h; rfl

end

/-! ### The names -/

/-- **An evaluation's name is its own.** -/
theorem readName_inj {a b : Read} (h : a.name = b.name) : a = b := by
  have h := congrArg String.toList h
  have key : ∀ {c c' : Nat} {r r' : Int},
      Nat.toDigits 10 c ++ (rotSuffix r).toList = Nat.toDigits 10 c' ++ (rotSuffix r').toList →
      c = c' ∧ r = r' := by
    intro c c' r r' h
    have h' : Nat.toDigits 10 c ++ ((rotSuffix r).toList ++ []) =
        Nat.toDigits 10 c' ++ ((rotSuffix r').toList ++ []) := by simpa using h
    obtain ⟨h1, h2⟩ := peel_digits (rot_stop r .nil) (rot_stop r' .nil) h'
    exact ⟨h1, (peel_rot .nil .nil h2).1⟩
  cases a <;> cases b <;>
    simp [Read.name, String.toList_append, toString_string] at h <;>
    first
    | (obtain ⟨rfl, rfl⟩ := key h; rfl)
    | (rw [toDigits_inj h])

section
variable {F : Type}

/-- **The name of a table of products is its own**, if its vectors have columns and no shift. -/
theorem tableName_inj {a b : Nat × Limbs F × Limbs F}
    (ha : 0 < a.2.1.len ∧ 0 < a.2.2.len ∧ a.2.1.shift = none ∧ a.2.2.shift = none)
    (hb : 0 < b.2.1.len ∧ 0 < b.2.2.len ∧ b.2.1.shift = none ∧ b.2.2.shift = none)
    (h : tableName a = tableName b) : a = b := by
  obtain ⟨g, x, y⟩ := a
  obtain ⟨g', x', y'⟩ := b
  have h := congrArg String.toList h
  simp [tableName, String.toList_append, toString_string] at h
  obtain ⟨rfl, h'⟩ := peel_digits (s := '_' :: _) (t := '_' :: _) (by rfl) (by rfl) h
  simp only [List.cons.injEq, true_and] at h' ha hb
  have after : ∀ u : List Char, After ('_' :: 'X' :: '_' :: u) := fun u =>
    .inr ⟨'X', _, rfl, by decide, by decide⟩
  obtain ⟨h1, h⟩ := peel_cols ha.1 hb.1 (after _) (after _) h'
  simp only [List.cons.injEq, true_and] at h
  have h2 := (peel_cols (s := []) (t := []) ha.2.1 hb.2.1 .nil .nil (by simpa using h)).1
  rw [base_of_none ha.2.2.1, base_of_none hb.2.2.1] at h1
  rw [base_of_none ha.2.2.2, base_of_none hb.2.2.2] at h2
  rw [h1, h2]

/-- **The name of a bucket is its own.** -/
theorem bucketName_inj {s t : Nat} (h : targetName (.sel s) = targetName (.sel t)) : s = t :=
  idxName_inj (b := "Q_BUCKET_") h

variable [DecidableEq F] (P : DProgram F)

/-- **The name of a vector is its own**, among the vectors that the program names. -/
theorem vecName_inj {v w : Limbs F} (hv : 0 < v.len) (hw : 0 < w.len)
    (hv' : v.shift.isSome = true → v ∈ P.shifted) (hw' : w.shift.isSome = true → w ∈ P.shifted)
    (h : P.vecName v = P.vecName w) : v = w := by
  -- Strategy: the columns and the rotation come off, so both vectors have the same base. Without a
  -- shift that is all. With a shift both are in the list of the shifted vectors with this base:
  -- either it has one element, or the name ends with the place in the list.
  have h := congrArg String.toList h
  have tail : ∀ {t : List Char}, (t = [] ∨ ∃ n, t = '_' :: Nat.toDigits 10 n) → After t := by
    rintro t (rfl | ⟨n, rfl⟩); exacts [.nil, .digits n]
  have shifted : ∀ {v : Limbs F}, v.shift.isSome = true → ∃ t : List Char,
      (P.vecName v).toList = "SHIFTED_LIMBS_".toList ++ ((colsName v).toList ++ t) ∧
      t = if (P.shifted.filter (·.base = v.base)).length ≤ 1 then []
        else '_' :: Nat.toDigits 10 ((P.shifted.filter (·.base = v.base)).idxOf v) := by
    intro v hv
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hv
    refine ⟨_, ?_, rfl⟩
    simp only [DProgram.vecName, hs]
    split <;> simp [String.toList_append, toString_string]
  have plain : ∀ {v : Limbs F}, v.shift = none →
      (P.vecName v).toList = "LIMBS_".toList ++ (colsName v).toList := by
    intro v hv
    simp [DProgram.vecName, hv, String.toList_append, toString_string]
  cases hs : v.shift.isSome <;> cases ht : w.shift.isSome
  · simp only [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hs ht
    rw [plain hs, plain ht] at h
    have := (peel_cols (s := []) (t := []) hv hw .nil .nil
      (by simpa using List.append_cancel_left h)).1
    rwa [base_of_none hs, base_of_none ht] at this
  · simp only [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hs
    obtain ⟨t, h', -⟩ := shifted ht
    rw [plain hs, h'] at h
    simp at h
  · simp only [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at ht
    obtain ⟨t, h', -⟩ := shifted hs
    rw [plain ht, h'] at h
    simp at h
  · obtain ⟨t, h1, h2⟩ := shifted hs
    obtain ⟨t', h1', h2'⟩ := shifted ht
    rw [h1, h1'] at h
    have a : After t := tail (by rw [h2]; split; exacts [.inl rfl, .inr ⟨_, rfl⟩])
    have a' : After t' := tail (by rw [h2']; split; exacts [.inl rfl, .inr ⟨_, rfl⟩])
    obtain ⟨hb, rfl⟩ := peel_cols hv hw a a' (List.append_cancel_left h)
    have mv : v ∈ P.shifted.filter (·.base = w.base) := by simp [hv' hs, hb]
    have mw : w ∈ P.shifted.filter (·.base = w.base) := by simp [hw' ht]
    rw [h2, hb] at h2'
    split at h2'
    · next hl =>
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.1
          (Nat.le_antisymm hl (List.length_pos_of_mem mv))
        rw [hx] at mv mw
        rw [List.mem_singleton.1 mv, List.mem_singleton.1 mw]
    · simp only [List.cons.injEq, true_and] at h2'
      exact (List.idxOf_inj mv).1 (toDigits_inj h2')

/-- **The name of a coefficient list is its own**, among those of the program. -/
theorem runName_inj {a b : RunKind × List F} (ha : a ∈ P.runs) (hb : b ∈ P.runs)
    (h : P.runName a = P.runName b) : a = b := by
  have h := congrArg String.toList h
  obtain ⟨k, l⟩ := a
  obtain ⟨k', l'⟩ := b
  have digit : ∀ {n : Nat} {t : List Char}, 'B' :: t ≠ Nat.toDigits 10 n := by
    intro n t h
    obtain ⟨c, u, e, hc⟩ := digits_cons n
    rw [e, List.cons.injEq] at h
    rw [← h.1] at hc; exact absurd hc (by decide)
  cases k <;> cases k' <;>
    simp [DProgram.runName, String.toList_append, toString_string] at h
  · exact (List.idxOf_inj (List.mem_filter.2 ⟨ha, by simp⟩)).1 (toDigits_inj h)
  · exact absurd h.symm digit
  · exact absurd h digit
  · exact (List.idxOf_inj (List.mem_filter.2 ⟨ha, by simp⟩)).1 (toDigits_inj h)

end

/-- The characters of a number in the short hexadecimal form. -/
theorem hexMin_toList (n : Nat) :
    (NumFmt.show n .hexMin).toList = '0' :: 'x' :: Nat.toDigits 16 n := by
  simp only [NumFmt.show, Midfall.Gen.hexDigits]
  by_cases h : n = 0
  · subst h; rfl
  · simp [h, Nat.toDigits_ne_nil, String.toList_append]

/-- A number in the short hexadecimal form reads back. -/
theorem hexMin_inj {i j : Nat} (h : NumFmt.show i .hexMin = NumFmt.show j .hexMin) : i = j := by
  have h := congrArg String.toList h
  simp only [hexMin_toList, List.cons.injEq, true_and] at h
  exact toDigits16_inj h

/-- **The name of a scalar is its own**: among those of the key's table, and among the small
    ones. -/
theorem constName_inj {p : ℕ} [NeZero p] (P : DProgram (Fr p)) {c d : Fr p}
    (hc : DProgram.pooled c = true → c ∈ P.pool) 
    (h : P.constName c = P.constName d) : c = d := by
  cases h1 : DProgram.pooled c <;> cases h2 : DProgram.pooled d <;>
    simp only [DProgram.constName, h1, h2, ite_true, ite_false, Bool.false_eq_true] at h
  · exact ZMod.val_injective p (hexMin_inj (String.append_right_inj _ |>.1 h))
  · have h := congrArg String.toList h
    simp [String.toList_append, toString_string] at h
  · have h := congrArg String.toList h
    simp [String.toList_append, toString_string] at h
  · have h := congrArg String.toList h
    simp [String.toList_append, toString_string] at h
    exact (List.idxOf_inj (hc h1)).1 (toDigits_inj h)

/-! ### Kinds of names -/

/-- **The kind of a name**, from its first letters: 0 is a name of the other sections, and each
    kind of the direct quotient has a number of its own. -/
def kindOf : List Char → Nat
  | 'Q' :: '_' :: 'B' :: _ => 1
  | 'Q' :: '_' :: 'M' :: _ | 'Q' :: '_' :: 'R' :: _ | 'Y' :: '_' :: 'P' :: _ => 2
  | 'Y' :: 'P' :: _ => 3
  | 'E' :: 'V' :: _ => 4
  | 'L' :: 'I' :: _ | 'S' :: 'H' :: _ => 5
  | 'T' :: '_' :: _ => 6
  | 'C' :: 'O' :: _ => 7
  | 'Q' :: 'C' :: _ => 8
  | 'Q' :: 'K' :: _ => 9
  | _ => 0

/-- The name is of no kind of the direct quotient. -/
def otherOk (x : String) : Bool := kindOf x.toList == 0

/-- A literal name. -/
theorem otherOk_lit {l : List Char} (h : (kindOf l == 0) = true) :
    otherOk (String.ofList l) = true := by rwa [otherOk, String.toList_ofList]

/-- `otherOk "…"` is true, if it is. -/
simproc_decl otherLit (otherOk _) := litProof otherOk ``otherOk_lit

/-- **No constant of the other sections has a name of one of these kinds.** -/
theorem otherOk_declared (m : Midfall.Gen.LayoutPlan) (code cert : Nat) :
    ∀ q ∈ declared m code cert, otherOk q.1 = true := by
  simp only [declared, List.forall_mem_cons, otherLit, List.not_mem_nil, false_implies,
    implies_true, and_true]

end Midfall.Proofs.Coverage.Text.Direct
