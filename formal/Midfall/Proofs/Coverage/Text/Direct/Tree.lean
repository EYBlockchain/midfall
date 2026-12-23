import Midfall.Gen.Plan.Direct.Parts
import Midfall.Proofs.Coverage.Text.Direct.Table
import Midfall.Proofs.Coverage.Text.Interpreter

/-!
# Midfall.Proofs.Coverage.Text.Direct.Tree: the gates' lines and the helpers can be printed

## Purpose
The direct quotient writes each gate polynomial line by line, with calls of helpers for the long
sums. This file proves that the lines pass the text test: every name is a variable, a function or a
constant with the right value, and every comment is one line that the reader drops.
Layer: coverage (SPEC §3).

## Main definitions
* `ExprText T D g e`: the constants that the lines of `e` name are in the table `T`.
* `LinesText`: the test, of lines that depend on the number of declared variables.

## Main statements
* `exprText_of_gate` (`Section.lean`): every gate polynomial of the program has its constants in
  the table.
* `noteOk_note`, `note_undirected`: a comment made with `note` is one inert line, without
  directional characters.
* `gen_text`: **the lines of an expression can be printed.**
* `sumBody_text`, `degreeBody_text`, `productBody_text`: so can the helpers.

## Proof strategy
The pass is a recursion on the expression, and so is the proof. A line is an assignment with at most
one call; the test of such a statement is `codeOk_withCall`. Comments with names from the circuit go
through `note`, which replaces a text that is not one inert line or has a directional character.

## Assumptions
The table has the names of the direct quotient (`Entries`).

## Not covered
The section and the lists of functions: `Midfall.Proofs.Coverage.Text.Direct.Section`.

## References
PLAN §3, decision 107; ADR 0009; `Midfall.Gen.Plan.Direct.Tree`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text.Direct
open Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2 Midfall.Gen Midfall.Gen.Direct Midfall.Gen.Quotient
open Midfall.Spec.Text Midfall.Proofs

/-! ### Comments and variables -/

/-- **A comment made with `note` is one inert line**, whatever the text `s` is: it has none of the
    characters at which solc ends a comment, and not the word `@solidity` (`isInert`). So the reader
    of the texts drops the whole comment, and no part of `s` becomes code.

    What it does not say: that solc compiles a text with this comment. solc also refuses a comment
    whose directional characters do not match; `note_undirected` is about those. That there is no
    third reason is not proved: the rules of solc's scanner are not in Lean. -/
@[text_ok] theorem noteOk_note (s : String) : noteOk (note s) = true := by
  unfold note noteOk; split
  · next h => exact (Bool.and_eq_true _ _ ▸ h).1
  · decide

/-- **A comment made with `note` has no directional character**, whatever the text `s` is: none of
    U+202A to U+202E and U+2066 to U+2069 (`isDirectional`). solc refuses a comment in which these
    do not match, and a comment without any has nothing to match. No other theorem needs this: the
    statements are about texts that solc accepts. -/
theorem note_undirected (s : String) : (note s).toList.any isDirectional = false := by
  unfold note; split
  · next h => rw [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2
  · decide

/-- The case of the review: a gate name with an override that is not closed. -/
example : (note "gate \u202e name").toList.any isDirectional = false := note_undirected _

-- A name with one of the nine characters, or with a line end, is replaced; other names are kept,
-- also with letters that are written from right to left (U+05D0) and the neighbours of the ranges.
#guard [0x202a, 0x202b, 0x202c, 0x202d, 0x202e, 0x2066, 0x2067, 0x2068, 0x2069, 0x0a].all fun n =>
  note s!"gate {Char.ofNat n} name" == "(not a one-line comment)"
#guard [0x20, 0x5d0, 0x2027, 0x202f, 0x2065, 0x206a].all fun n =>
  note s!"gate {Char.ofNat n} name" == s!"gate {Char.ofNat n} name"

/-- Plain pieces with a plain separator make a plain comment. -/
theorem plain_intercalate {s : String} (hs : plain s = true) {l : List String}
    (h : ∀ x ∈ l, plain x = true) : plain (s.intercalate l) = true := by
  rw [plain, String.toList_intercalate]
  induction l with
  | nil => rfl
  | cons a l ih =>
      have ha : a.toList.all plainChar = true := h a (by simp)
      cases l with
      | nil => simpa using ha
      | cons b l =>
          have hs : s.toList.all plainChar = true := hs
          rw [List.map_cons, List.map_cons, List.intercalate_cons_cons, List.all_append,
            List.all_append, ha, hs]
          simpa using ih fun x hx => h x (by simp [hx])

/-- No word of Yul has a digit in second place. -/
theorem reserved_second {x : String} (h : isReserved x = true) :
    (x.toList.drop 1).head?.any Char.isDigit = false := by
  rw [isReserved, Bool.or_eq_true] at h
  rcases h with h | h
  · revert x; simp only [List.contains_iff_mem]; decide
  · unfold YulSemantics.EVM.parse at h
    split at h <;> first | decide | exact absurd h (by simp)

/-- **The variables of the lines**: `e`, `t1`, `t2`, … -/
@[text_ok] theorem varOk_reg (k : Nat) : varOk (reg k) = true := by
  unfold reg
  split
  · decide +kernel
  · obtain ⟨c, t, h, hc⟩ := digits_cons k
    have hl : (idxName "t" k).toList = 't' :: c :: t := by
      rw [idxName, String.toList_append, toList_toString, h]; rfl
    have hw := wordOk_nat k
    rw [wordOk, toList_toString, h] at hw
    have hr : isReserved (idxName "t" k) = false := by
      cases hr : isReserved (idxName "t" k) with
      | false => rfl
      | true => have := reserved_second hr; rw [hl] at this; simp [hc] at this
    have hn : ∀ s : String, (s.toList.drop 1).head?.any Char.isDigit = false →
        (idxName "t" k == s) = false := by
      intro s hs; rw [beq_eq_false_iff_ne]; rintro rfl; rw [hl] at hs; simp [hc] at hs
    simp only [varOk, varWord, hl, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨⟨rfl, by rw [List.all_cons, hw]; rfl⟩, .inr ?_⟩
    rw [← hl, String.ofList_toList]
    simp only [nameOk, hr, asmTable, List.lookup, hn "true" (by decide), hn "false" (by decide),
      solIdent, hl, Bool.not_false, Option.isNone_none, Bool.and_true, Bool.and_eq_true]
    refine ⟨rfl, List.all_eq_true.2 fun d hd => ?_⟩
    have := List.all_eq_true.1 hw d hd
    simp only [Char.isAlphanum, Bool.or_eq_true] at this ⊢
    tauto

section
variable {p : ℕ} {D : Placed p} {T : Table}

/-- The rest of a name: the size of a helper. -/
theorem varOk_sized {α : Type} {base size : String} {sizes : List α} (hb : preOk base = true)
    (hs : wordOk size = true) : varOk (sized base sizes size) = true := by
  unfold sized; split
  · exact varOk_of_pre hb
  · simp only [text_ok, String.append_assoc, hb, hs]

/-- The names of the helpers. -/
@[text_ok] theorem varOk_sumName (n : Nat) : varOk (sumName D n) = true :=
  varOk_sized (by simp only [text_ok]) (by simp only [text_ok])
@[text_ok, inherit_doc varOk_sumName] theorem varOk_degreeName (n : Nat) :
    varOk (degreeName D n) = true :=
  varOk_sized (by simp only [text_ok]) (by simp only [text_ok])
@[text_ok, inherit_doc varOk_sumName] theorem varOk_productName (n k : Nat) :
    varOk (productName D n k) = true :=
  varOk_sized (by simp only [text_ok]) (by simp only [text_ok])

/-! ### Expressions -/

/-- **The constants that the lines of an expression name are in the table.** The expression belongs
    to a polynomial of gate `g`. -/
def ExprText (T : Table) (D : Placed p) (g : Nat) : DExpr (Fr p) → Prop
  | .const c => pOk T true (constPX D c) = true
  | .one => True
  | .read s => fmtOk T (D.addr s) (.name s.name) = true
  | .neg a => ExprText T D g a
  | .add a b | .mul a b => ExprText T D g a ∧ ExprText T D g b
  | .sum cs v => fmtOk T (D.runAddr (.linear, cs)) (.name (D.P.runName (.linear, cs))) = true ∧
      fmtOk T (D.vecAddr v) (.name (D.P.vecName v)) = true
  | .pairs cs x y =>
      fmtOk T (D.runAddr (.byDegree, cs)) (.name (D.P.runName (.byDegree, cs))) = true ∧
      fmtOk T (D.tableAddr (g, x, y)) (.name (tableName (g, x, y))) = true

/-- Without the factors 1 it names no more. -/
theorem ExprText.strip {g : Nat} {e : DExpr (Fr p)} (h : ExprText T D g e) :
    ExprText T D g e.strip := by
  induction e with
  | neg a ih => exact ih h
  | add a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | mul a b iha ihb =>
      simp only [DExpr.strip]
      split
      · exact ihb h.2
      · split
        · exact iha h.1
        · exact ⟨iha h.1, ihb h.2⟩
  | _ => exact h

/-- **An expression in one line can be printed.** -/
theorem px_text (hT : Entries T D) {g : Nat} {e : DExpr (Fr p)} (h : ExprText T D g e) :
    pOk T true (px D e) = true := by
  have v : nameOk T "r" = true := hT.var _ (by simp only [text_ok])
  have q : nameOk T hole = true := hT.var _ (by simp only [hole, text_ok])
  induction e with
  | const c => exact h
  | one => rfl
  | read s => simp only [px, pn, text_ok]; exact h
  | neg a ih => simp only [px, pv, text_ok, v, ih h]
  | add a b iha ihb => simp only [px, pv, paddmod, text_ok, v, iha h.1, ihb h.2]
  | mul a b iha ihb => simp only [px, pv, pmulmod, text_ok, v, iha h.1, ihb h.2]
  | sum | pairs => simp only [px, pv, text_ok, q]

/-- **The call in a line can be printed**: its function has a name, its operands are constants. -/
theorem callOf_text {g : Nat} {e : DExpr (Fr p)} (h : ExprText T D g e) :
    ∀ c ∈ callOf D g e, varOk c.fn = true ∧ c.args.all (pOk T true) = true := by
  induction e with
  | neg a ih => exact ih h
  | add a b iha ihb | mul a b iha ihb =>
      simp only [callOf, List.forall_mem_append]; exact ⟨iha h.1, ihb h.2⟩
  | sum cs v | pairs cs x y =>
      simp only [callOf, List.forall_mem_singleton, pn, text_ok, h.1, h.2]
  | _ => simp [callOf]

/-! ### Lines -/

/-- The lines can be printed, however many variables are declared. -/
def LinesText (T : Table) (l : Lines) : Prop := ∀ d, okL T true (l d).1 = true

/-- Two lists of lines. -/
theorem LinesText.then {a b : Lines} (ha : LinesText T a) (hb : LinesText T b) :
    LinesText T (a.then b) := fun d => by
  simp only [Lines.then, text_ok, ha d, hb _]

/-- **A line can be printed**, if its value and its call can. -/
theorem lineOf_text (hT : Entries T D) {k : Nat} {e : PExpr} {s : String} {cs : List HelperCall}
    (he : pOk T true e = true)
    (hc : ∀ c ∈ cs, varOk c.fn = true ∧ c.args.all (pOk T true) = true) :
    LinesText T (lineOf k e s cs) := fun d => by
  have v : nameOk T (reg k) = true := hT.var _ (varOk_reg k)
  have hp : (cs.flatMap fun h => h.notes.map fun t => c' (note t)).all (triviaOk true) = true := by
    simp only [List.all_eq_true, List.mem_flatMap, List.mem_map]
    rintro _ ⟨c, -, t, -, rfl⟩
    simp only [c', text_ok]
  simp only [lineOf, okL_cons, okL_nil, codeOk_pre, codeOk_post (noteOk_note s), hp, Bool.true_and,
    Bool.and_true]
  cases cs with
  | nil => dsimp only; split <;> simp only [text_ok, v, he]
  | cons c cs =>
      have := hc c (by simp)
      exact codeOk_withCall v (hT.var _ this.1) this.2 he

/-- Lines for two operands can be printed, if those for the operands can. -/
theorem binary_text (hT : Entries T D) {g : Nat} {o : Op3} {sgn : String} {a b : DExpr (Fr p)}
    {la lb : Nat → Lines} {k : Nat} (ha : ExprText T D g a) (hb : ExprText T D g b)
    (hla : ∀ k, LinesText T (la k)) (hlb : ∀ k, LinesText T (lb k)) :
    LinesText T (binary D g o sgn a b la lb k) := by
  have v : nameOk T "r" = true := hT.var _ (by simp only [text_ok])
  have w : ∀ k, nameOk T (reg k) = true := fun k => hT.var _ (varOk_reg k)
  unfold binary
  split
  · exact (hla k).then (lineOf_text hT (by simp only [pv, text_ok, v, w, px_text hT hb])
      (callOf_text hb))
  · split
    · exact (hlb k).then (lineOf_text hT (by simp only [pv, text_ok, v, w, px_text hT ha])
        (callOf_text ha))
    · exact ((hla k).then (hlb (k + 1))).then
        (lineOf_text hT (by simp only [pv, text_ok, v, w]) (by simp))

/-- **The lines of an expression can be printed.** -/
theorem gen_text (hT : Entries T D) {g : Nat} (e : DExpr (Fr p)) (h : ExprText T D g e) (k : Nat) :
    LinesText T (gen D g e k) := by
  -- Strategy: induction on the expression. The pass looks through a `-b` in a sum, so for a
  -- negation the statement is needed for what is under it as well.
  have v : nameOk T "r" = true := hT.var _ (by simp only [text_ok])
  have w : ∀ k, nameOk T (reg k) = true := fun k => hT.var _ (varOk_reg k)
  have small : ∀ {e : DExpr (Fr p)} {k : Nat} {s : String}, ExprText T D g e →
      LinesText T (lineOf k (px D e) s (callOf D g e)) := fun h =>
    lineOf_text hT (px_text hT h) (callOf_text h)
  suffices H : (∀ k, LinesText T (gen D g e k)) ∧
      ∀ b, e = .neg b → ∀ k, LinesText T (gen D g b k) from H.1 k
  clear k
  induction e with
  | const | one | read | sum | pairs =>
      refine ⟨fun k => ?_, by simp⟩
      unfold gen; split
      · exact small h
      · exact fun _ => rfl
  | neg a ih =>
      refine ⟨fun k => ?_, by rintro b ⟨⟩; exact (ih h).1⟩
      unfold gen; split
      · exact small h
      · exact ((ih h).1 k).then (lineOf_text hT (by simp only [pv, text_ok, v, w]) (by simp))
  | mul a b iha ihb =>
      refine ⟨fun k => ?_, by simp⟩
      unfold gen; split
      · exact small h
      · exact binary_text hT h.1 h.2 (iha h.1).1 (ihb h.2).1
  | add a b iha ihb =>
      refine ⟨fun k => ?_, by simp⟩
      unfold gen; split
      · exact small h
      · split
        · next h' => cases h'
        · next b h' =>
            cases h'
            split
            · exact binary_text hT h.1 h.2 (iha h.1).1 fun _ _ => rfl
            · exact (((iha h.1).1 k).then ((ihb h.2).2 b rfl (k + 1))).then
                (lineOf_text hT (by simp only [pv, paddmod, text_ok, v, w]) (by simp))
        · next h' => cases h'; exact binary_text hT h.1 h.2 (iha h.1).1 (ihb h.2).1
        · next h' => cases h'
        · exact fun _ => rfl

/-! ### The helpers -/

/-- The variables and parameters of the helpers. -/
theorem helperVars (hT : Entries T D) : ∀ x ∈ ["r", "s", "t", "xs", "ys", "coeffs", "exprs"],
    nameOk T x = true := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact hT.var _ (by simp only [text_ok])

/-- The first line of a helper. Its call of itself has no comment inside. -/
theorem barrier_text (hT : Entries T D) {x f : String} {rets args : List String}
    (hx : nameOk T x = true) (hf : varOk f = true) (hr : rets.all (nameOk T) = true)
    (ha : args.all (nameOk T) = true) : codeOk T true (barrierPC x rets f args) = true := by
  have : (args.map pv).all (pOk T false) = true := by
    rw [List.all_map]; exact ha
  simp only [barrierPC, c', text_ok, hx, hr, hT.var f hf, this]

/-- A word of an array can be named, if the array can. -/
theorem wordPX_text {a : String} (ha : nameOk T a = true) (i : Nat) (r : RegionName) (n : Nat) :
    pOk T true (wordPX a i r n) = true := by
  unfold wordPX; split <;> simp only [pv, pm, padd, text_ok, ha]
@[inherit_doc wordPX_text]
theorem romPX_text {a : String} (ha : nameOk T a = true) (i w : Nat) :
    pOk T true (romPX a i w) = true := by
  unfold romPX; split <;> simp only [pv, pm, padd, text_ok, ha]

/-- A sum of products can be printed, if its factors can. -/
theorem dot_text (hT : Entries T D) {ts : List (PExpr × PExpr)}
    (h : ∀ t ∈ ts, pOk T true t.1 = true ∧ pOk T true t.2 = true) :
    okL T true (dotPC ts) = true := by
  have hs := helperVars hT "s" (by simp)
  have hr := helperVars hT "r" (by simp)
  rw [dotPC, okL_map]
  intro t ht
  have := h t.1 (List.fst_mem_of_mem_zipIdx ht)
  dsimp only
  split <;> simp only [paddmod, pmulmod, pv, text_ok, hs, hr, this]

/-- The word with the modulus. -/
theorem loadR_text (hT : Entries T D) {x : String} (hx : varOk x = true) :
    codeOk T true (loadR D x) = true := by
  simp only [loadR, pn, text_ok, hT.var x hx, hT.modulus]

/-- **The body of `sum_exprs` can be printed.** -/
theorem sumBody_text (hT : Entries T D) (cs : List (Fr p)) (at' : Nat → RegionName × Nat) :
    okL T true (sumBody D cs at') = true := by
  have hv := helperVars hT
  have hb := barrier_text hT (rets := ["s"]) (args := ["coeffs", "exprs"])
    (hv "coeffs" (by simp)) (varOk_sumName (D := D) cs.length)
    (List.all_eq_true.2 fun x hx => hv x (by revert hx; simp; tauto))
    (List.all_eq_true.2 fun x hx => hv x (by revert hx; simp; tauto))
  have hl := loadR_text hT (x := "r") (by simp only [text_ok])
  simp only [sumBody, okL_cons, hb, hl, Bool.true_and]
  refine dot_text hT (List.forall_mem_map.2 fun c _ => ⟨?_, ?_⟩)
  · exact romPX_text (hv "coeffs" (by simp)) _ _
  · exact wordPX_text (hv "exprs" (by simp)) _ _ _

/-- **The body of `sum_exprs_by_degree` can be printed.** -/
theorem degreeBody_text (hT : Entries T D) (cs : List (Fr p)) (at' : Nat → Nat) :
    okL T true (degreeBody D cs at') = true := by
  have hv := helperVars hT
  have hb := barrier_text hT (rets := ["s"]) (args := ["coeffs", "t"])
    (hv "coeffs" (by simp)) (varOk_degreeName (D := D) cs.length)
    (List.all_eq_true.2 fun x hx => hv x (by revert hx; simp; tauto))
    (List.all_eq_true.2 fun x hx => hv x (by revert hx; simp; tauto))
  have hl := loadR_text hT (x := "r") (by simp only [text_ok])
  simp only [degreeBody, okL_cons, hb, hl, Bool.true_and]
  refine dot_text hT (List.forall_mem_map.2 fun c _ => ⟨?_, ?_⟩)
  · exact romPX_text (hv "coeffs" (by simp)) _ _
  · exact wordPX_text (hv "t" (by simp)) _ _ _

/-- **The body of the function for a table of products can be printed.** -/
theorem productBody_text (hT : Entries T D) (nx ny : Nat) (ts : Nat → Nat)
    (xs ys : Nat → RegionName × Nat) : okL T true (productBody D nx ny ts xs ys) = true := by
  have hv := helperVars hT
  have hb := barrier_text hT (rets := []) (args := ["t", "xs", "ys"])
    (hv "t" (by simp)) (varOk_productName (D := D) nx ny)
    (by simp) (List.all_eq_true.2 fun x hx => hv x (by revert hx; simp; tauto))
  have hl := loadR_text hT (x := "r") (by simp only [text_ok])
  simp only [productBody, okL_cons, hb, hl, text_ok, hv "s" (by simp)]
  refine fun k _ => ⟨?_, ?_⟩
  · have hn : noteOk s!"T[{k}] = {" + ".intercalate ((pairsAt nx ny k).map fun q =>
        s!"xs[{q.1}]*ys[{q.2}]")}" = true := by
      refine noteOk_plain ?_
      simp only [text_ok]
      refine plain_intercalate (by simp only [text_ok]) (List.forall_mem_map.2 fun q _ => ?_)
      simp only [text_ok]
    rw [okL_prePC _ _ (by simpa only [c', text_ok] using hn)]
    refine dot_text hT (List.forall_mem_map.2 fun q _ => ⟨?_, ?_⟩)
    · exact wordPX_text (hv "xs" (by simp)) _ _ _
    · exact wordPX_text (hv "ys" (by simp)) _ _ _
  · split <;> simp only [text_ok, hv "t" (by simp)]

end

end Midfall.Proofs.Coverage.Text.Direct
