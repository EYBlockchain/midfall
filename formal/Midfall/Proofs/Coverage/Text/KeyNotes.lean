import Midfall.Proofs.Coverage.Text.Direct.Tree
import Midfall.Proofs.Coverage.Text.Key
import Midfall.Proofs.QuotientPart

/-!
# Midfall.Proofs.Coverage.Text.KeyNotes: the comments of the direct quotient's table of constants

## Purpose
With the direct quotient the key contract has a table of constants, and each word has a comment that
names it and writes it as a formula. The text test asks that a comment is a single line that tells
solc nothing. This file proves it for the comments of every plan. Layer: coverage (SPEC §3).

## Main definitions
None.

## Main statements
* `plain_symConst`, `plain_runName`, `plain_constName`: the pieces of these comments have no line
  break and no at sign.
* `direct_notes`: **the comments of the direct quotient's constants can be printed.**

## Proof strategy
No comment here has a name from the circuit in it. All pieces are fixed words, decimal and
hexadecimal numbers, which are plain.

## Assumptions
None.

## Not covered
That the formula in a comment is the value of the word: comments are not part of what is proved.

## References
`Midfall/Gen/Plan/Direct/Constants.lean` (`tableWordsOf`), `Midfall/Gen/Plan/Direct/Comment.lean`
(`symConst`); PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Midfall.Gen Midfall.Gen.Direct Midfall.Ir Midfall.Halo2 Midfall.Spec.Text Midfall.Proofs

/-- A number in hexadecimal is plain. -/
theorem plain_hexMin (n : Nat) : plain (NumFmt.show n .hexMin) = true := by
  have h := plain_hexDigits n
  rw [plain, String.toList_ofList] at h
  rw [plain, Direct.hexMin_toList, List.all_cons, List.all_cons, h]
  rfl

section
variable {p : ℕ}

/-- A constant as a formula is plain. -/
theorem plain_symConst (c : Fr p) : plain (symConst c) = true := by
  have h : ∀ x : Nat, plain (if x < 1024 then toString x
      else if 2 ^ x.log2 = x then s!"2^{x.log2}" else NumFmt.show x .hexMin) = true := by
    intro x
    split
    · exact plain_nat x
    · split
      · simp only [text_ok, plainLit]
      · exact plain_hexMin x
  unfold symConst
  dsimp only
  split
  · have := h (-c).val
    simp only [toString_string] at this
    simp only [plain_append, toString_string, this, plainLit, Bool.and_self]
  · exact h _

/-- The name of a coefficient list is plain. -/
theorem plain_runName (P : DProgram (Fr p)) (c : RunKind × List (Fr p)) :
    plain (P.runName c) = true := by
  unfold DProgram.runName
  dsimp only
  split <;> simp only [text_ok, plainLit]

/-- The name of a constant is plain. -/
theorem plain_constName (P : DProgram (Fr p)) (c : Fr p) : plain (P.constName c) = true := by
  unfold DProgram.constName
  split
  · simp only [text_ok, plainLit]
  · rw [plain_append, plain_hexMin]; simp only [plainLit, Bool.and_self]

/-- Comment lines before the first word of a list keep the comments good. -/
theorem headWords_notes {t : List String} (ht : ∀ s ∈ t, noteOk s = true) {ws : List TableWord}
    (h : ∀ w ∈ ws, w.heads = [] ∧ noteOk w.label = true) :
    ∀ w ∈ headWords t ws, w.heads.all noteOk = true ∧ noteOk w.label = true := by
  have h' : ∀ w ∈ ws, w.heads.all noteOk = true ∧ noteOk w.label = true := fun w hw =>
    ⟨by rw [(h w hw).1]; rfl, (h w hw).2⟩
  cases ws with
  | nil => exact fun _ hw => absurd hw List.not_mem_nil
  | cons w ws =>
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨List.all_eq_true.2 ht, (h' w (List.mem_cons_self ..)).2⟩
      · exact h' v (List.mem_cons_of_mem _ hv)

/-- **The comments of the table of constants can be printed**, for every placed program. -/
theorem tableWords_notes (D : Placed p) :
    NotesOk ((tableWordsOf D).map fun w => (w.heads, w.label)) := by
  -- Strategy: each word is in the list of a run or in the pool. All pieces of its comments are
  -- plain.
  intro n hn
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hn
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨c, -, hw⟩ := List.mem_flatMap.1 hw
    have hc := plain_runName D.P c
    refine headWords_notes ?_ ?_ w hw
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      constructor
      · refine noteOk_plain ?_
        cases c.1 <;> simp only [text_ok, hc, plainLit, Bool.and_self]
      · refine noteOk_plain ?_
        simp only [text_ok, hc, plainLit, Bool.true_and, Bool.and_true]
        exact Direct.plain_intercalate (by simp only [plainLit])
          (List.forall_mem_map.2 fun q _ => plain_symConst q)
    · refine List.forall_mem_map.2 fun q _ => ⟨rfl, noteOk_plain ?_⟩
      simp only [text_ok, hc, plain_symConst, plainLit, Bool.and_self]
  · refine headWords_notes ?_ ?_ w hw
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        noteLit]
    · refine List.forall_mem_map.2 fun q _ => ⟨rfl, noteOk_plain ?_⟩
      simp only [text_ok, plain_constName, plain_symConst, plainLit, Bool.and_self]

end

/-- **The comments of the direct quotient's part of the key contract can be printed.** -/
theorem direct_notes (p : Plan) (d : DirectPlan) : NotesOk (blockOf p d).code.notes :=
  tableWords_notes (p.placed d)

end Midfall.Proofs.Coverage.Text
