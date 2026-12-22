import Midfall.Proofs.Text.Lines

/-!
# Midfall.Proofs.Text.Exprs: a printed expression has the tokens of its Yul

## Purpose
First half of the induction on trees: names, numbers, calls, expressions, on one line or on several.
Layer 6 (`Proofs`) of SPEC §5.3.

## Main definitions
* `TableOk`: no constant has the name of a word of Yul's.

## Main statements
* `reads_name`, `reads_fmt`, `reads_word`: a name, a number, a word of Yul.
* `code_call`: a call, given its arguments.
* `code_expr`: the lines of an expression. `reads_show`: an expression on one line.

## Proof strategy
Mutual structural induction on an expression and a list of expressions, one case for each form of
`CExpr.lines`. The hypothesis is the generator's test `exprOk` (`Midfall.Gen.Printable`), which has
the same recursion. The arguments of a call are kept as a list of lists of tokens (`List.Forall₂`),
and the commas come in one lemma for each layout (`code_flatArgs`, `lines_tallArgs`).

## Assumptions
None.

## References
SPEC §9, "Text to tree"; PLAN §3 decisions 59 and 75; `docs/SKELETON.md` §10.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Text
open YulSemantics YulSemantics.EVM Midfall.Ir Midfall.Spec.Text Midfall.Gen
open Tok (ident punct)
variable {T : Table} {cm : Bool}

/-! ### Literal pieces, names, numbers -/

/-- The table gives no value to a word that Yul or the printer uses. -/
def TableOk (T : Table) : Prop := ∀ x, isReserved x = true → T.lookup x = none

/-- A word of Yul is one token. -/
theorem reads_word (hT : TableOk T) {x : String} (h : solIdent x = true ∧ isReserved x = true) :
    Reads T x [ident x] := by
  have := lex_ident (T := T) h.1
  rwa [hT x h.2] at this

/-- Spaces are no token. -/
theorem reads_sp (k : Nat) : Reads T (sp k) [] := by
  have := lex_spaces (T := T) k []
  rw [List.append_nil] at this
  rw [Reads, sp, String.toList_ofList, this]; rfl

/-- Spaces end with a space, or are empty. -/
theorem ends_sp (k : Nat) : Ends (sp k).toList := by
  intro c hc
  rw [sp, String.toList_ofList] at hc
  obtain ⟨-, rfl⟩ := List.mem_replicate.1 (List.mem_of_getLast? hc)
  rfl

/-- A string ends as its second part does, if that is not empty. -/
theorem ends_append {a b : String} (h : b.toList.getLast?.any (!isWordChar ·) = true) :
    Ends (a ++ b).toList := by
  intro c hc
  rw [String.toList_append, List.getLast?_append] at hc
  cases hs : b.toList.getLast? with
  | none => simp [hs] at h
  | some d => simp [hs] at h hc; exact hc ▸ h

/-- **A name of a tree** that passed the test is one token, the one `tokensOf` gives it. -/
theorem reads_name {x : String} (h : nameOk T x = true) : Reads T x [nameTok x] := by
  simp only [nameOk, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  have := lex_ident (T := T) h.1.1
  rw [h.2] at this
  rw [nameTok, h.1.2]; exact this

/-- `0x` and hexadecimal digits, `k` zeros in front of them. -/
theorem reads_hex {k n : Nat} (h : k ≠ 0 ∨ n ≠ 0) :
    Reads T ("0x" ++ String.ofList (List.replicate k '0') ++ hexDigits n) [.num n] := by
  have := lex_hex (T := T) h
  simpa [Reads] using this

/-- Only 0 has no hexadecimal digit. -/
theorem hexDigits_isEmpty (n : Nat) : (hexDigits n).isEmpty = true ↔ n = 0 := by
  by_cases h : n = 0 <;> simp [hexDigits, h]

/-- **A number is read back**, in every format that passed the test. -/
theorem reads_fmt {c : Nat} {f : NumFmt} (h : fmtOk T c f = true) :
    Reads T (f.show c) [.num c] := by
  have h0 : c ≠ 0 → Reads T ("0x" ++ hexDigits c) [.num c] := fun hc => by
    simpa using reads_hex (T := T) (k := 0) (.inr hc)
  induction f with
  | dec => exact lex_dec c
  | hexEven =>
      simp only [NumFmt.show, hexDigits_isEmpty]
      split
      · next hc => subst hc; exact reads_hex (k := 2) (n := 0) (.inl (by simp))
      · next hc =>
        split
        · exact reads_hex (k := 1) (.inr hc)
        · exact h0 hc
  | hexMin =>
      simp only [NumFmt.show, hexDigits_isEmpty]
      split
      · next hc => subst hc; exact reads_hex (k := 1) (n := 0) (.inl (by simp))
      · next hc => exact h0 hc
  | hexPad k =>
      refine reads_hex ?_
      by_cases hc : c = 0
      · subst hc; left; simpa [fmtOk, hexDigits] using h
      · exact .inr hc
  | name s =>
      simp only [fmtOk, Bool.and_eq_true, beq_iff_eq] at h
      have := lex_ident (T := T) h.1
      rwa [h.2] at this
  | pad k f ih =>
      have := lex_spaces (T := T) k (f.show c).toList
      rw [Reads, NumFmt.show, String.toList_append, String.toList_ofList, this]
      exact ih h

/-- Every built-in's name is a word of Yul. -/
theorem opName_word (o : EVM.Op) : solIdent (opName o) = true ∧ isReserved (opName o) = true := by
  cases o <;> exact ⟨by decide, by decide⟩

/-! ### Commas -/

/-- The first item, a comma, the others. -/
theorem commas_cons (t : List Tok) {ts : List (List Tok)} (h : ts ≠ []) :
    commas (t :: ts) = t ++ punct ',' :: commas ts := by
  cases ts with
  | nil => exact absurd rfl h
  | cons u ts => simp [commas, List.intercalate_cons_cons]

/-- The comma and the space that the printer puts between items. -/
theorem reads_comma : Reads T ", " [punct ','] := by rfl

/-- `Starts` of a string that is known: a test. -/
theorem starts_lit {s : String} (h : s.toList.head?.all (!isWordChar ·) = true) :
    Starts s.toList := by
  intro c hc; rw [hc] at h; simpa using h

/-- `Ends` of a string that is known: a test. -/
theorem ends_lit {s : String} (h : s.toList.getLast?.all (!isWordChar ·) = true) :
    Ends s.toList := by
  intro c hc; rw [hc] at h; simpa using h

/-- Strings with commas between them. -/
theorem reads_commas {ss : List String} {ts : List (List Tok)} (h : List.Forall₂ (Reads T) ss ts) :
    Reads T (", ".intercalate ss) (commas ts) := by
  induction h with
  | nil => rfl
  | @cons s t ss ts hs h ih =>
      cases h with
      | nil => simpa [commas] using hs
      | cons h' h =>
          rw [String.intercalate_cons_cons, commas_cons t (by simp), String.append_assoc]
          exact hs.append (reads_comma.append ih (.inr (ends_lit rfl)))
            (.inl (by simp [Starts, isWordChar]))

/-! ### Calls and expressions -/

/-- The last line of `glue p s` ends as `s` does. -/
theorem ends_glue {p : List String} {s : String} {T' : Table} {ts : List Tok}
    (hp : Code T' cm p ts) (h : s.toList.getLast?.any (!isWordChar ·) = true) :
    ∀ l ∈ (glue p s).getLast?, Ends l.toList := by
  obtain ⟨p, l, -, -, rfl, -⟩ := hp
  rw [glue_concat]
  intro m hm
  obtain rfl : l ++ s = m := by simpa using hm
  exact ends_append h

/-- The arguments of a call on one line. -/
theorem code_flatArgs {as : List (List String)} {ts : List (List Tok)}
    (h : List.Forall₂ (Code T cm) as ts) (hne : as ≠ []) :
    Code T cm (callLines.flatArgs as) (commas ts) := by
  induction h with
  | nil => exact absurd rfl hne
  | @cons a t as ts ha h ih =>
      cases h with
      | nil => simpa [callLines.flatArgs, commas] using ha
      | cons h' h =>
          rw [commas_cons t (by simp), callLines.flatArgs]
          · have := (ha.glue reads_comma (starts_lit rfl)).cat (ih (by simp))
              (.inr (ends_glue ha rfl))
            simpa using this
          · simp

/-- The arguments of a call, each on a line of its own. -/
theorem lines_tallArgs {as : List (List String)} {ts : List (List Tok)}
    (h : List.Forall₂ (Code T cm) as ts) (ind : Nat) :
    Lines T cm (callLines.tallArgs ind as) (commas ts) := by
  have hsp : ∀ {a t}, Code T cm a t → Code T cm (cat [sp (ind + 4)] a) t := fun ha => by
    simpa using (reads_sp (ind + 4)).code.cat ha (.inr (by simpa using ends_sp _))
  induction h with
  | nil => exact .nil
  | @cons a t as ts ha h ih =>
      cases h with
      | nil => simpa [callLines.tallArgs, commas] using (hsp ha).lines
      | cons h' h =>
          rw [commas_cons t (by simp), callLines.tallArgs]
          · have h1 := (hsp ha).glue (s := ",") (us := [punct ',']) rfl (starts_lit rfl)
            have := h1.lines.append ih
            simpa using this
          · simp

/-- **A call's lines**, given those of its arguments. -/
theorem code_call {f : String} {t : Tok} (hf : Reads T f [t]) {as : List (List String)}
    {ts : List (List Tok)} (h : List.Forall₂ (Code T cm) as ts) (ind : Nat) (tall : Bool) :
    Code T cm (callLines ind tall f as) (t :: punct '(' :: commas ts ++ [punct ')']) := by
  have ho : Reads T (f ++ "(") [t, punct '('] := hf.append (us := [punct '(']) rfl
    (.inl (starts_lit rfl))
  have hc : Reads T ")" [punct ')'] := rfl
  unfold callLines
  split
  · have := ((Lines.one ho.line).append (lines_tallArgs h ind)).code (cm := cm)
      ((reads_sp ind).append hc (.inl (starts_lit rfl))).code
    simpa using this
  · refine Code.glue (ts := [t, punct '('] ++ commas ts) ?_ hc (starts_lit rfl)
    by_cases hne : as = []
    · subst hne; cases h; exact ho.code
    · refine ho.code.cat (code_flatArgs h hne) (.inr ?_)
      rintro l hl
      obtain rfl : f ++ "(" = l := by simpa using hl
      exact ends_append rfl

/-- Spaces before lines. -/
theorem code_sp (k : Nat) {q : List String} {ts : List Tok} (h : Code T cm q ts) :
    Code T cm (cat [sp k] q) ts := by
  simpa using (reads_sp k).code.cat h (.inr (by simpa using ends_sp k))

/-- A comment, with spaces before it. -/
theorem line_cmt (k : Nat) {s : String} (h : noteOk s = true) :
    LineIs T true (sp k ++ cmt s) [] := by
  have hc : (sp k ++ cmt s).toList = List.replicate k ' ' ++ (cmt s).toList := by
    rw [String.toList_append, sp, String.toList_ofList]
  have hs : (cmt s).toList = '/' :: '/' :: (if s.isEmpty then [] else ' ' :: s.toList) := by
    unfold cmt; split <;> simp
  have hi : isInert (if s.isEmpty then [] else ' ' :: s.toList) = true := by
    split
    · rfl
    · exact inert_cons (.inl rfl) h
  refine ⟨?_, ?_, by simp⟩
  · rw [hc, dropComment_append (by simp [List.mem_replicate]), hs, dropComment.eq_1,
      ite_eq_left hi, lex_spaces]
    rfl
  · rw [hc, hs]
    have := not_newline_of_inert hi
    simp_all [List.mem_replicate]

/-- Lines without a token. -/
theorem lines_empty {ls : List String} (h : ∀ l ∈ ls, LineIs T cm l []) : Lines T cm ls [] := by
  induction ls with
  | nil => exact .nil
  | cons l ls ih => exact .cons (h l (by simp)) (ih fun m hm => h m (by simp [hm]))

/-- The comments before an expression. -/
theorem lines_note {t : String} {ts : List String} (hcm : cm = true)
    (h : ∀ s ∈ t :: ts, noteOk s = true) (ind : Nat) :
    Lines T cm (cmt t :: ts.map (sp ind ++ cmt ·)) [] := by
  subst hcm
  refine lines_empty fun l hl => ?_
  rcases List.mem_cons.1 hl with rfl | hl
  · simpa [sp] using line_cmt (T := T) 0 (h t (by simp))
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
    exact line_cmt ind (h s (by simp [hs]))

/-- The string `app` prints. -/
theorem reads_app {f : String} {t : Tok} (hf : Reads T f [t]) {ss : List String}
    {ts : List (List Tok)} (h : List.Forall₂ (Reads T) ss ts) :
    Reads T (app f ss) (t :: punct '(' :: commas ts ++ [punct ')']) := by
  have h1 : Reads T (f ++ "(") [t, punct '('] := hf.append (us := [punct '(']) rfl
    (.inl (starts_lit rfl))
  have := (h1.append (reads_commas h) (.inr (ends_append rfl))).append (b := ")")
    (us := [punct ')']) rfl (.inl (starts_lit rfl))
  simpa [app] using this

mutual
/-- **An expression's lines have the tokens of its Yul.** -/
theorem code_expr (hT : TableOk T) : ∀ (e : CExpr) (ind : Nat) (tall : Bool), exprOk T cm e = true →
    Code T cm (e.lines ind tall) (exprToks e.toExpr)
  | .lit c f, ind, tall, h => (reads_fmt h).code
  | .var x, ind, tall, h => (reads_name h).code
  | .builtin o as, ind, tall, h =>
      code_call (reads_word hT (opName_word o)) (code_args hT as _ h) ind tall
  | .call f as, ind, tall, h => by
      simp only [exprOk, Bool.and_eq_true] at h
      exact code_call (reads_name h.1) (code_args hT as _ h.2) ind tall
  | .brk e, ind, tall, h => code_expr hT e ind true h
  | .pad k e, ind, tall, h => code_sp k (code_expr hT e ind false h)
  | .note [] e, ind, tall, h => by
      simp only [exprOk, Bool.and_eq_true] at h
      exact code_expr hT e ind false h.2
  | .note (t :: ts) e, ind, tall, h => by
      simp only [exprOk, Bool.and_eq_true, List.isEmpty_cons, Bool.or_false, List.all_eq_true] at h
      exact (lines_note h.1.1 h.1.2 ind).code (code_sp ind (code_expr hT e ind false h.2))
/-- The same for the arguments of a call. -/
theorem code_args (hT : TableOk T) : ∀ (es : List CExpr) (ind : Nat), argsOk T cm es = true →
    List.Forall₂ (Code T cm) (argLines ind es) (argToks (toExprL es))
  | [], _, _ => .nil
  | e :: es, ind, h => by
      simp only [argsOk, Bool.and_eq_true] at h
      exact .cons (code_expr hT e ind false h.1) (code_args hT es ind h.2)
end

mutual
/-- An expression on one line, its comments left out. -/
theorem reads_show (hT : TableOk T) : ∀ (e : CExpr), exprOk T cm e = true →
    Reads T e.show (exprToks e.toExpr)
  | .lit c f, h => reads_fmt h
  | .var x, h => reads_name h
  | .builtin o as, h => reads_app (reads_word hT (opName_word o)) (reads_showL hT as h)
  | .call f as, h => by
      simp only [exprOk, Bool.and_eq_true] at h
      exact reads_app (reads_name h.1) (reads_showL hT as h.2)
  | .brk e, h => reads_show hT e h
  | .pad k e, h => (reads_sp k).append (reads_show hT e h) (.inr (ends_sp k))
  | .note _ e, h => by
      simp only [exprOk, Bool.and_eq_true] at h
      exact reads_show hT e h.2
/-- The same for the arguments of a call. -/
theorem reads_showL (hT : TableOk T) : ∀ (es : List CExpr), argsOk T cm es = true →
    List.Forall₂ (Reads T) (showL es) (argToks (toExprL es))
  | [], _ => .nil
  | e :: es, h => by
      simp only [argsOk, Bool.and_eq_true] at h
      exact .cons (reads_show hT e h.1) (reads_showL hT es h.2)
end

end Midfall.Proofs.Text
