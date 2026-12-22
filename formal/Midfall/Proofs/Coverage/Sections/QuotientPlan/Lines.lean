import Midfall.Proofs.Coverage.Sections.QuotientPlan.Text

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan.Lines: the estimate at moved addresses

## Purpose
The bytes and the gas that the planner estimates for the printed lines of a gate do not change when
the gate's addresses are moved. Layer: coverage (SPEC §3, §11).

## Main definitions
* `EvalWord.up`, `QStep.up`, `QIdent.up`: a word, a line and an identity, moved.
* `InRange`: an address of a gate, `0x100 ≤ a < 0x10000`.
* `StepFits d`: a line whose address is in range before and after moving.

## Main statements
* `show_hexEven`: an address in range is printed with six characters, none a parenthesis.
* `estimate_up`: the estimate is the same.

## Proof strategy
Only a load has an address. Its line is a fixed text, the address, and a fixed text. In range the
address has the same number of characters, and no call ends in it (`count_append`).

## Assumptions
The range: with an address below `0x100` the line would be shorter. The planner tests the range
(`gatesInRange`).

## Not covered
Nothing.

## References
`Midfall/Gen/Plan/Quotient/Choice.lean` (`linesBytes`, `linesGas`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient

/-! ### An address in hexadecimal -/

/-- No hexadecimal digit is a parenthesis. -/
theorem paren_digits (n : Nat) : '(' ∉ Nat.toDigits 16 n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  have hd : ∀ k < 16, '(' ≠ Nat.digitChar k := by decide
  rw [Nat.toDigits_eq_ite (by decide)]
  split
  · next h => rw [List.mem_singleton]; exact hd n h
  · rw [List.mem_append, List.mem_singleton, not_or]
    exact ⟨ih _ (Nat.div_lt_self (by omega) (by decide)), hd _ (Nat.mod_lt _ (by decide))⟩

/-- An address of the gates: two bytes and more than two digits, so that it is printed with four. -/
def InRange (a : Nat) : Prop := 0x100 ≤ a ∧ a < 0x10000

/-- **An address in range is printed with six characters**, none of them a parenthesis. -/
theorem show_hexEven {a : Nat} (h : InRange a) :
    (NumFmt.show a .hexEven).toList.length = 6 ∧ '(' ∉ (NumFmt.show a .hexEven).toList := by
  have h1 : (Nat.toDigits 16 a).length ≤ 4 :=
    (Nat.length_toDigits_le_iff (by decide) (by decide)).2 h.2
  have h2 : ¬ (Nat.toDigits 16 a).length ≤ 2 := fun h' =>
    absurd ((Nat.length_toDigits_le_iff (by decide) (by decide)).1 h') (by have := h.1; omega)
  have h3 := paren_digits a
  have h0 : a ≠ 0 := by have := h.1; omega
  have he : (hexDigits a).toList = Nat.toDigits 16 a := by
    rw [hexDigits, ite_eq_right h0, String.toList_ofList]
  have hn : (hexDigits a).isEmpty = false := by
    rw [Bool.eq_false_iff, ne_eq, String.isEmpty_iff]
    intro h; rw [h] at he; rw [← he] at h2; simp at h2
  simp only [NumFmt.show, hn, Bool.false_eq_true, ite_false]
  rw [← String.length_toList, he]
  split
  · simp only [String.toList_append, he, List.length_append]
    exact ⟨by simp; omega, by simp [h3]⟩
  · simp only [String.toList_append, he, List.length_append]
    exact ⟨by simp; omega, by simp [h3]⟩

/-! ### The steps, moved -/

/-- A word of an evaluation, `d` bytes higher, also when it has a name. -/
def _root_.Midfall.Ir.Qvm.EvalWord.up (d : Nat) : EvalWord → EvalWord
  | .at a => .at (a + d)
  | .sym s a => .sym s (a + d)

/-- **A step, moved**: only a load has an address. -/
def _root_.Midfall.Ir.Qvm.QStep.up (d : Nat) : QStep → QStep
  | .load x a f => .load x (a + d) f
  | s => s

/-- An identity, moved. -/
def _root_.Midfall.Ir.Qvm.QIdent.up (d : Nat) (i : QIdent) : QIdent :=
  { i with steps := i.steps.map (QStep.up d) }

/-- **The move does not change the digits of a step**: a load prints its address as a name, or the
    address is in range before and after. -/
def StepFits (d : Nat) : QStep → Prop
  | .load _ a f => (∃ s, f = .name s) ∨ (f = .hexEven ∧ InRange a ∧ InRange (a + d))
  | _ => True

/-! ### The printed lines -/

/-- The lines of a step in a block, without indentation. -/
def stepLines (s : QStep) : List String := (linesL 4 (s.toPCode 0).toCst).map unindent

/-- The lines of two lists of statements are the lines of the first and those of the second. -/
theorem linesL_append (n : Nat) (a b : List Cst) :
    linesL n (a ++ b) = linesL n a ++ linesL n b := by
  induction a with
  | nil => rfl
  | cons c a ih => rw [List.cons_append, linesL, linesL, ih, List.append_assoc]

/-- Two lists of statements are translated one after the other. -/
theorem toCstL_append (a b : List PCode) : toCstL (a ++ b) = toCstL a ++ toCstL b := by
  induction a with
  | nil => rfl
  | cons c a ih => rw [List.cons_append, toCstL, toCstL, ih, List.append_assoc]

/-- **The printed lines of a gate's steps** are those of each step, in order. -/
theorem lines_steps (ss : List QStep) :
    (linesL 4 (toCstL (ss.map (QStep.toPCode 0)))).map unindent = ss.flatMap stepLines := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.map_cons, toCstL, linesL_append, List.map_append, ih]; rfl

/-- **The lines of a gate for the estimate**: a brace, the lines of the steps, and lines that depend
    on the result and the target only. -/
theorem estLines_eq (e : NExpr) (t : Target) : ∃ u v : List String, ∀ i : QIdent,
    i.res = (gateIdent e t (some 1)).res → i.target = (gateIdent e t (some 1)).target →
    (linesL 0 (toCstL (identPC estMap i))).map unindent = u ++ i.steps.flatMap stepLines ++ v := by
  refine ⟨[unindent (sp 0 ++ "{")], ?_, fun i hr ht => ?_⟩
  rotate_left
  · rw [identPC, identEvalPC, hr, ht, toCstL, PCode.toCst, linesL_append, linesL, Cst.lines,
      toCstL_append, linesL_append, linesL]
    simp only [List.map_append, List.append_assoc, List.map_nil, List.nil_append,
      show estMap.dataBase = 0 from rfl, lines_steps, Nat.zero_add, List.map_cons]
    rfl

/-- The characters of a load's line. -/
theorem load_line (x : String) (a : Nat) (f : NumFmt) :
    stepLines (.load x a f) = [String.ofList ("let ".toList ++ (x.toList ++ " := mload(".toList) ++
      ((f.show a).toList ++ [')']))] := by
  have : linesL 4 ((QStep.load x a f).toPCode 0).toCst =
      [sp 4 ++ "let " ++ x ++ (" := " ++ ("mload" ++ "(" ++ f.show a ++ ")"))] := by
    simp [QStep.toPCode, PCode.toCst, PExpr.toCExpr, linesL, Cst.lines, CExpr.lines, argLines,
      callLines, callLines.flatArgs, cat, glue, YulSemantics.EVM.opName]
  rw [stepLines, this, List.map_singleton, unindent]
  congr 2
  simp [String.toList_append, sp]

/-- The weight of a line in the estimate of the gas. -/
def lineGas (l : String) : Nat := 4 + (callGas.map fun c => c.2 * occurs l c.1).sum

/-- **A step's line keeps its length and its calls when the step is moved.** -/
theorem stepLines_up {d : Nat} {s : QStep} (h : StepFits d s) :
    ((stepLines (s.up d)).map fun l => l.length + 1).sum =
        ((stepLines s).map fun l => l.length + 1).sum ∧
      ((stepLines (s.up d)).map lineGas).sum = ((stepLines s).map lineGas).sum := by
  cases s with
  | load x a f =>
    rcases h with ⟨s, rfl⟩ | ⟨rfl, h1, h2⟩
    · rw [QStep.up, load_line, load_line]; exact ⟨rfl, rfl⟩
    · obtain ⟨l1, p1⟩ := show_hexEven h1
      obtain ⟨l2, p2⟩ := show_hexEven h2
      have hocc : ∀ (P : List Char) (b : Nat), '(' ∉ (NumFmt.show b .hexEven).toList →
          ∀ c ∈ callGas, occurs (String.ofList (P ++ ((NumFmt.show b .hexEven).toList ++ [')'])))
            c.1 = count c.1.toList P := by
        intro P b hb c hc
        have hw : '(' ∈ c.1.toList.getLast? := by
          revert c; decide
        rw [occurs_eq (by rintro h; rw [h] at hw; cases hw), String.toList_ofList]
        exact count_append hw (by simp [hb]) P
      rw [QStep.up, load_line, load_line]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, String.length_ofList,
        List.length_append, l1, l2, true_and, lineGas]
      congr 3
      refine List.map_congr_left fun c hc => ?_
      rw [hocc _ _ p1 c hc, hocc _ _ p2 c hc]
  | _ => exact ⟨rfl, rfl⟩

/-- **The estimate of a gate's Yul does not change when its steps are moved.** -/
theorem estimate_up {d : Nat} {e e' : NExpr} {t : Target}
    (h : gateIdent e' t (some 1) = (gateIdent e t (some 1)).up d)
    (hs : ∀ s ∈ (gateIdent e t (some 1)).steps, StepFits d s) :
    linesBytes (estLines e' t) = linesBytes (estLines e t) ∧
      linesGas (estLines e' t) = linesGas (estLines e t) := by
  obtain ⟨u, v, H⟩ := estLines_eq e t
  rw [estLines, estLines, h, H ((gateIdent e t (some 1)).up d) rfl rfl, H _ rfl rfl]
  have key : ∀ (f : String → Nat) (ss : List QStep),
      (∀ s ∈ ss, ((stepLines (s.up d)).map f).sum = ((stepLines s).map f).sum) →
      (((ss.map (QStep.up d)).flatMap stepLines).map f).sum =
        ((ss.flatMap stepLines).map f).sum := by
    intro f ss hss
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, List.sum_append,
        hss s (List.mem_cons_self ..), ih fun s hs => hss s (List.mem_cons_of_mem _ hs)]
  constructor
  · simp only [linesBytes, List.map_append, List.sum_append, QIdent.up,
      key _ _ fun s h => (stepLines_up (hs s h)).1]
  · change (List.map lineGas _).sum / 2 = (List.map lineGas _).sum / 2
    simp only [List.map_append, List.sum_append, QIdent.up,
      key _ _ fun s h => (stepLines_up (hs s h)).2]

end Midfall.Proofs.Coverage.QuotientPlan
