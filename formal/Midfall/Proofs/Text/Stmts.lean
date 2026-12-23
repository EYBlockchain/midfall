import Midfall.Proofs.Text.Exprs

/-!
# Midfall.Proofs.Text.Stmts: a printed statement list has the tokens of its Yul

## Purpose
Second half of the induction on trees. `lines_csts` is the theorem about the printer: for every tree
that passes the test `cstsOk`, at every indentation, the lines that `linesL` prints have the tokens
of the tree's Yul. Layer 6 (`Proofs`) of SPEC §5.3.

## Main definitions
* `forLines`: the lines of a loop, given those of its parts.

## Main statements
* `reads_inlineBlk`: a block on one line. `lines_block`: a block on several.
* `lines_for`: a loop, in its four layouts. `lines_case`: a case of a `switch`.
* `lines_cst`, `lines_csts`: a statement, a list of statements.

## Proof strategy
Mutual structural induction on a statement and a list of statements, one case for each form of
`Cst.lines`. The parameter `cm` says whether comments may be printed; it is `false` for a block that
the printer puts on one line, where a comment would hide the statements behind it, and there the
lines are joined with spaces (`reads_joined`). Changes of indentation cost nothing, because spaces
in front of a line change no token (`line_sp_iff`).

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

/-! ### Changes of spaces and comments -/

/-- `unindent` takes away spaces in front, nothing else. -/
theorem unindent_spec (l : String) :
    ∃ k, l.toList = List.replicate k ' ' ++ (unindent l).toList := by
  refine ⟨(l.toList.takeWhile (· = ' ')).length, ?_⟩
  rw [unindent, String.toList_ofList]
  conv_lhs => rw [← List.takeWhile_append_dropWhile (p := (· = ' ')) (l := l.toList)]
  congr 1
  refine List.eq_replicate_iff.2 ⟨rfl, fun c hc => ?_⟩
  simpa using List.all_eq_true.1 List.all_takeWhile c hc

/-- The tokens of a line do not depend on the spaces before it. -/
theorem line_sp_iff (k : Nat) {l : String} {ts : List Tok} :
    LineIs T cm (sp k ++ l) ts ↔ LineIs T cm l ts := by
  have h : (sp k ++ l).toList = List.replicate k ' ' ++ l.toList := by
    rw [String.toList_append, sp, String.toList_ofList]
  have hd : lex T [] (dropComment (sp k ++ l).toList) = lex T [] (dropComment l.toList) := by
    rw [h, dropComment_append (by simp [List.mem_replicate]), lex_spaces]
  have hm : ∀ c, c ≠ ' ' → (c ∈ (sp k ++ l).toList ↔ c ∈ l.toList) := by
    intro c hc; rw [h]; simp [List.mem_replicate, hc]
  constructor <;> rintro ⟨h1, h2, h3⟩
  · exact ⟨hd ▸ h1, (hm _ (by decide)).not.1 h2, fun h => (hm _ (by decide)).not.1 (h3 h)⟩
  · exact ⟨hd ▸ h1, (hm _ (by decide)).not.2 h2, fun h => (hm _ (by decide)).not.2 (h3 h)⟩

/-- The tokens of a line stay when its indentation is taken away. -/
theorem line_unindent {l : String} {ts : List Tok} (h : LineIs T cm l ts) :
    LineIs T cm (unindent l) ts := by
  obtain ⟨k, hk⟩ := unindent_spec l
  rw [← line_sp_iff k]
  rwa [show sp k ++ unindent l = l from String.toList_inj.1 (by
    rw [String.toList_append, sp, String.toList_ofList, hk])]

/-- `Lines` is kept by a change of each line that keeps the lines' tokens. -/
theorem Lines.map {ls : List String} {ts : List Tok} {f : String → String} (h : Lines T cm ls ts)
    (hf : ∀ l us, LineIs T cm l us → LineIs T cm (f l) us) : Lines T cm (ls.map f) ts := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (hf _ _ h) ih

/-- The comment `post` puts at the end of a line. -/
theorem line_post {l s : String} {ts : List Tok} (g : Nat) (hs : noteOk s = true)
    (h : LineIs T cm l ts) : LineIs T true (l ++ (sp g ++ "// " ++ s)) ts := by
  have hn : (sp g ++ "// " ++ s).toList = noteTail g s.toList := by
    simp [noteTail, sp]
  obtain ⟨k, hk⟩ := dropComment_append_noteTail (g := g)
    (fun hc => absurd (lex_chars h.toks _ hc) (by decide)) hs
  refine ⟨?_, ?_, by simp⟩
  · rw [String.toList_append, hn, hk]
    have := lex_append h.toks (reads_sp (T := T) k) (by simp) (.inl ?_)
    · simpa [sp] using this
    · cases k <;> simp [Starts, sp, List.replicate_succ, isWordChar]
  · rw [String.toList_append, hn]
    have := not_newline_of_inert (inert_noteTail (g := g) hs)
    simp [h.one, this]

/-- The comment `post` puts behind the last line of a statement changes no token. -/
theorem lines_post {ls : List String} {s : String} {ts : List Tok} (g : Nat)
    (hs : noteOk s = true) (h : Lines T true ls ts) :
    Lines T true (glue ls (sp g ++ "// " ++ s)) ts := by
  induction h with
  | nil =>
      have := line_post g hs (l := "") (ts := []) (cm := true) (T := T) ⟨rfl, by simp, by simp⟩
      exact .one (by simpa using this)
  | @cons l ls ts us h hl ih =>
      cases hl with
      | nil => exact .cons (line_post g hs h) .nil
      | cons h' hl => exact .cons h ih

/-! ### Blocks on one line -/

/-- A line without a comment, as a string. -/
theorem LineIs.reads {l : String} {ts : List Tok} (h : LineIs T false l ts) : Reads T l ts := by
  have := h.toks; rwa [dropComment_id (h.bare rfl)] at this

/-- The lines of a block without comments, put together with spaces. -/
theorem reads_joined {ls : List String} {ts : List Tok} (h : Lines T false ls ts) :
    Reads T (" ".intercalate (ls.map unindent)) ts := by
  induction h with
  | nil => rfl
  | @cons l ls ts us h hl ih =>
      have h1 := (line_unindent h).reads
      cases hl with
      | nil => simpa using h1
      | cons h' hl =>
          have := (h1.append (reads_sp 1) (.inl (starts_lit rfl))).append ih
            (.inr (ends_append rfl))
          simpa [String.intercalate_cons_cons, sp] using this

/-- **A block on one line.** -/
theorem reads_inlineBlk {ls : List String} {ts : List Tok} (wide : Bool)
    (h : Lines T false ls ts) : Reads T (inlineBlk wide ls) (braces ts) := by
  unfold inlineBlk
  split
  · next h0 =>
      cases List.isEmpty_iff.1 h0; cases h
      split <;> rfl
  · have := ((show Reads T "{ " [punct '{'] from rfl).append (reads_joined h)
      (.inr (ends_lit rfl))).append (b := " }") (us := [punct '}']) rfl (.inl (starts_lit rfl))
    simpa [braces] using this

/-- A line without a comment is one, where comments are allowed too. -/
theorem LineIs.any {l : String} {ts : List Tok} (h : LineIs T false l ts) : LineIs T cm l ts :=
  ⟨h.toks, h.one, fun _ => h.bare rfl⟩

/-- Lines without comments can be continued. -/
theorem Lines.toCode {l : String} {ls : List String} {ts : List Tok}
    (h : Lines T false (l :: ls) ts) : Code T cm (l :: ls) ts := by
  induction ls generalizing l ts with
  | nil => cases h with | cons h hl => cases hl; simpa using h.reads.code
  | cons m ls ih => cases h with | cons h hl => simpa using (Lines.one h.any).code (ih hl)

/-- **The post block of a tall loop.** -/
theorem lines_tallPost {ls : List String} {ts : List Tok} (ind : Nat) (h : Lines T false ls ts) :
    Lines T cm (tallPost ind ls) (braces ts ++ [punct '{']) := by
  have hs : ∀ {s us}, Reads T s us → Reads T (sp (ind + 4) ++ s) us := fun hs =>
    (reads_sp (ind + 4)).append hs (.inr (ends_sp _))
  cases h with
  | nil => exact .one (hs (show Reads T "{} {" [punct '{', punct '}', punct '{'] from rfl)).line
  | @cons l ls ts us h hl =>
      have h1 : Reads T (sp (ind + 4) ++ "{ " ++ unindent l) (punct '{' :: ts) :=
        (hs (show Reads T "{ " [punct '{'] from rfl)).append (line_unindent h).reads
          (.inr (ends_append rfl))
      have h2 : Lines T false (ls.map (sp (ind + 6) ++ unindent ·)) us :=
        hl.map fun l us h => (line_sp_iff _).2 (line_unindent h)
      have h3 := (Lines.cons h1.line h2).toCode (cm := cm)
      have h4 := (h3.glue (s := " } {") (us := [punct '}', punct '{']) rfl (starts_lit rfl)).lines
      simpa [tallPost, braces] using h4

/-! ### Statements -/

/-- The tokens of a block are those of its parts, one after the other. -/
theorem tokensOf_append (a b : Block EVM.Op) : tokensOf (a ++ b) = tokensOf a ++ tokensOf b := by
  induction a with
  | nil => rfl
  | cons s a ih => simp [tokensOf, ih]

/-- The tokens of the cases of a `switch` that are given by a function. -/
theorem caseToks_map {α : Type} (js : List α) (k : α → Nat) (b : α → Block EVM.Op) :
    caseToks (js.map fun j => (.number (k j), b j)) =
      js.flatMap fun j => ident "case" :: .num (k j) :: braces (tokensOf (b j)) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [caseToks, exprToks, ih]

/-- Lines given by a function on a list. -/
theorem Lines.flatMap {α : Type} {js : List α} {f : α → List String} {g : α → List Tok}
    (h : ∀ j ∈ js, Lines T cm (f j) (g j)) : Lines T cm (js.flatMap f) (js.flatMap g) := by
  induction js with
  | nil => exact .nil
  | cons j js ih =>
      simp only [List.flatMap_cons]
      exact (h j (by simp)).append (ih fun i hi => h i (by simp [hi]))

/-- The first line of `cat [s] q` starts as `s` does. -/
theorem starts_cat {s : String} (h : s.toList.head?.any (!isWordChar ·) = true) (q : List String) :
    ∀ l ∈ (Gen.cat [s] q).head?, Starts l.toList := by
  have : ∀ r : String, Starts (s ++ r).toList := by
    intro r c hc
    cases hs : s.toList with
    | nil => simp [hs] at h
    | cons d s' => simp [hs] at h hc; exact hc ▸ h
  intro l hl
  cases q with
  | nil =>
      obtain rfl : s = l := by simpa [Gen.cat] using hl
      simpa using this ""
  | cons m q =>
      obtain rfl : s ++ m = l := by simpa [Gen.cat, glue] using hl
      exact this m

/-- A keyword and a space, after spaces. -/
theorem reads_kw (hT : TableOk T) (ind : Nat) {x y : String} (hy : y = x ++ " ")
    (h : solIdent x = true ∧ isReserved x = true) :
    Reads T (sp ind ++ y) [ident x] ∧ Ends (sp ind ++ y).toList := by
  subst hy
  refine ⟨(reads_sp ind).append ((reads_word hT h).append (reads_sp 1) (.inl (starts_lit rfl)))
    (.inr (ends_sp ind)), ?_⟩
  rw [← String.append_assoc]; exact ends_append rfl

/-- Names with commas between them. -/
theorem reads_names {xs : List String} (h : xs.all (nameOk T) = true) :
    List.Forall₂ (Reads T) xs (xs.map fun x => [nameTok x]) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact .cons (reads_name h.1) (ih h.2)

/-- The names on the left of `:=`. -/
theorem reads_targets {xs : List String} (h : (!xs.isEmpty && xs.all (nameOk T)) = true) :
    Reads T (", ".intercalate xs) (targets xs) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  rw [targets, h.1]
  exact reads_commas (reads_names h.2)

/-- Two strings with a space between them. -/
theorem Reads.space {a b : String} {ts us : List Tok} (ha : Reads T a ts) (hb : Reads T b us) :
    Reads T (a ++ " " ++ b) (ts ++ us) := by
  have := (ha.append (reads_sp 1) (.inl (starts_lit rfl))).append hb (.inr (ends_append rfl))
  simpa [show sp 1 = " " from rfl] using this

/-- A brace on a line of its own. -/
theorem reads_close (ind : Nat) : Reads T (sp ind ++ "}") [punct '}'] :=
  (reads_sp ind).append (us := [punct '}']) rfl (.inl (starts_lit rfl))

/-- **A block over several lines**, whose first line `hd {` is given. -/
theorem lines_block {hd b : List String} {ts us : List Tok} (ind : Nat)
    (h : Lines T cm hd (us ++ [punct '{'])) (hb : Lines T cm b ts) :
    Lines T cm (hd ++ b ++ [sp ind ++ "}"]) (us ++ braces ts) := by
  simpa [braces] using (h.append hb).append (.one (reads_close ind).line)

/-- `s`, then an opening brace. -/
theorem Reads.brace {s : String} {ts : List Tok} (h : Reads T s ts) :
    Reads T (s ++ " {") (ts ++ [punct '{']) := h.append rfl (.inl (starts_lit rfl))

/-- A trivia line has no token. -/
theorem line_trivia {t : Trivia} (h : triviaOk cm t = true) (ind : Nat) :
    LineIs T cm (t.line ind) [] := by
  cases t with
  | blank => exact ⟨rfl, by simp [Trivia.line], by simp [Trivia.line]⟩
  | spaces k => exact (reads_sp k).line
  | comment s | shifted k s =>
      simp only [triviaOk, Bool.and_eq_true] at h
      obtain ⟨rfl, h⟩ := h
      exact line_cmt _ h

/-- **A case of a `switch`**, given its head and its statements at both indentations. -/
theorem lines_case {f : CaseFmt} {hd : String} {us ts : List Tok} (hh : Reads T hd us) (ind : Nat)
    (hp : f.pre.all (triviaOk cm) = true) {b : Nat → List String}
    (hb : ∀ k, Lines T (cm && !f.flat) (b k) ts) :
    Lines T cm (f.pre.map (·.line ind) ++
      (if f.flat then [sp ind ++ hd ++ " " ++ inlineBlk false (b 0)]
       else [sp ind ++ hd ++ " {"] ++ b (ind + 4) ++ [sp ind ++ "}"])) (us ++ braces ts) := by
  have h1 : Lines T cm (f.pre.map (·.line ind)) [] := lines_empty fun l hl => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hl
    exact line_trivia (List.all_eq_true.1 hp t ht) ind
  have h2 : Reads T (sp ind ++ hd) us := (reads_sp ind).append hh (.inr (ends_sp ind))
  refine h1.append ?_
  split
  · next hf =>
      simp only [hf, Bool.not_true, Bool.and_false] at hb
      exact .one (h2.space (reads_inlineBlk false (hb 0))).line
  · next hf =>
      simp only [hf, Bool.not_false, Bool.and_true] at hb
      exact lines_block ind (.one h2.brace.line) (hb _)

/-- The same, with the leave to print comments as a hypothesis. -/
theorem lines_post' {c : List String} {s : String} {ts : List Tok} (g : Nat)
    (hcm : cm = true) (hs : noteOk s = true) (h : Lines T cm c ts) :
    Lines T cm (glue c (sp g ++ "// " ++ s)) ts := by
  subst hcm; exact lines_post g hs h

/-- The lines of a loop, as `Cst.lines` puts them together from those of its parts. -/
def forLines (ind : Nat) (i p b : Nat → List String) (c : String) : ForLayout → List String
  | .line => [sp ind ++ "for " ++ inlineBlk false (i 0) ++ " " ++ c ++ " " ++
      inlineBlk false (p 0) ++ " {"] ++ (b (ind + 4) ++ [sp ind ++ "}"])
  | .lineSp => [sp ind ++ "for " ++ inlineBlk true (i 0) ++ " " ++ c ++ " " ++
      inlineBlk true (p 0) ++ " {"] ++ (b (ind + 4) ++ [sp ind ++ "}"])
  | .broken => [sp ind ++ "for " ++ inlineBlk false (i 0), sp (ind + 4) ++ c,
      sp (ind + 4) ++ inlineBlk false (p 0) ++ " {"] ++ (b (ind + 4) ++ [sp ind ++ "}"])
  | .tall => [sp ind ++ "for {"] ++ i (ind + 8) ++
      [sp (ind + 4) ++ "}", sp (ind + 4) ++ c] ++ tallPost ind (p 0) ++
        (b (ind + 4) ++ [sp ind ++ "}"])
  | .flat => [sp ind ++ "for " ++ inlineBlk false (i 0) ++ " " ++ c ++ " " ++
      inlineBlk false (p 0) ++ " " ++ inlineBlk false (b 0)]

/-- **The lines of a loop**, given those of its parts. The layout `flat` prints the body on the line
    of the loop, so there the body's lines must read without comments. -/
theorem lines_for (hT : TableOk T) (ind : Nat) {i p b : Nat → List String} {c : String}
    {ti tc tp tb : List Tok} (lay : ForLayout) (hi : ∀ k, Lines T (cm && lay == .tall) (i k) ti)
    (hc : Reads T c tc) (hp : Lines T false (p 0) tp)
    (hb : ∀ k, Lines T (cm && lay != .flat) (b k) tb) :
    Lines T cm (forLines ind i p b c lay)
      (ident "for" :: braces ti ++ tc ++ braces tp ++ braces tb) := by
  obtain ⟨hf, hfe⟩ := reads_kw hT ind (x := "for") (y := "for ") rfl ⟨by decide, by decide⟩
  have hin : ∀ {s us}, Reads T s us → Reads T (sp (ind + 4) ++ s) us := fun hs =>
    (reads_sp (ind + 4)).append hs (.inr (ends_sp _))
  -- a head that ends with the body's brace, then the body on its own lines: every layout but `flat`
  have key : (lay != .flat) = true → ∀ {hd us}, Lines T cm hd (us ++ [punct '{']) →
      Lines T cm (hd ++ (b (ind + 4) ++ [sp ind ++ "}"])) (us ++ braces tb) := fun hl _ _ h => by
    have := hb (ind + 4)
    rw [hl, Bool.and_true] at this
    simpa using lines_block ind h this
  cases lay with
  | line | lineSp =>
      have hi := hi 0
      change Lines T (cm && false) _ _ at hi
      rw [Bool.and_false] at hi
      have := fun w => key rfl (.one (((((hf.append (reads_inlineBlk w hi) (.inr hfe)).space
        hc).space (reads_inlineBlk w hp)).brace).line))
      first | simpa [forLines] using this false | simpa [forLines] using this true
  | broken =>
      have hi := hi 0
      change Lines T (cm && false) _ _ at hi
      rw [Bool.and_false] at hi
      have := key rfl (us := ident "for" :: braces ti ++ tc ++ braces tp) (by
        simpa using ((Lines.one (hf.append (reads_inlineBlk false hi) (.inr hfe)).line).append
          (.one (hin hc).line)).append (.one (hin (reads_inlineBlk false hp)).brace.line))
      simpa [forLines] using this
  | tall =>
      have hi := hi (ind + 8)
      simp only [beq_self_eq_true, Bool.and_true] at hi
      have h0 : Reads T (sp ind ++ "for {") [ident "for", punct '{'] := by
        have := hf.append (b := "{") (us := [punct '{']) rfl (.inr hfe)
        rwa [String.append_assoc] at this
      have := key rfl (us := ident "for" :: braces ti ++ tc ++ braces tp) (by
        simpa [braces] using (((Lines.one h0.line).append hi).append ((Lines.one
          (reads_close (ind + 4)).line).append (.one (hin hc).line))).append
          (lines_tallPost ind hp))
      simpa [forLines] using this
  | flat =>
      have hi := hi 0
      have hb := hb 0
      change Lines T (cm && false) _ _ at hi hb
      rw [Bool.and_false] at hi hb
      have := Lines.one (cm := cm) ((((hf.append (reads_inlineBlk false hi) (.inr hfe)).space
        hc).space (reads_inlineBlk false hp)).space (reads_inlineBlk false hb)).line
      simpa [forLines] using this

mutual
/-- **A statement's lines have the tokens of its Yul**: the induction on the tree, one case for each
    form of the printer. -/
theorem lines_cst (hT : TableOk T) : ∀ (c : Cst) (cm : Bool) (ind : Nat), cstOk T cm c = true →
    Lines T cm (c.lines ind) (tokensOf c.toAst)
  | .letDecl xs none, cm, ind, h => by
      simp only [cstOk, Bool.and_true] at h
      obtain ⟨hk, he⟩ := reads_kw hT ind (x := "let") (y := "let ") rfl ⟨by decide, by decide⟩
      have := (hk.append (reads_targets h) (.inr he)).line (cm := cm)
      simpa [Cst.lines, Gen.cat, Cst.toAst, tokensOf, stmtToks] using Lines.one this
  | .letDecl xs (some e), cm, ind, h => by
      simp only [cstOk, Bool.and_eq_true (_ && _)] at h
      obtain ⟨hk, he⟩ := reads_kw hT ind (x := "let") (y := "let ") rfl ⟨by decide, by decide⟩
      have h1 := (hk.append (reads_targets h.1) (.inr he)).code (cm := cm)
      have h2 := (show Reads T " := " [punct ':'] from rfl).code.cat (code_expr hT e ind false h.2)
        (.inr (by simp [Ends, isWordChar]))
      simpa [Cst.lines, Cst.toAst, tokensOf, stmtToks] using
        (h1.cat h2 (.inl (starts_cat rfl _))).lines
  | .assign xs e, cm, ind, h => by
      simp only [cstOk, Bool.and_eq_true (_ && _)] at h
      have h1 := (((reads_sp ind).append (reads_targets h.1) (.inr (ends_sp ind))).append
        (show Reads T " := " [punct ':'] from rfl) (.inl (starts_lit rfl))).code (cm := cm)
      simpa [Cst.lines, Cst.toAst, tokensOf, stmtToks] using
        (h1.cat (code_expr hT e ind false h.2) (.inr fun l hl => by
          obtain rfl := Option.some.inj hl; exact ends_append rfl)).lines
  | .expr e, cm, ind, h => by
      simpa [Cst.lines, Cst.toAst, tokensOf, stmtToks] using
        (code_sp ind (code_expr hT e ind false h)).lines
  | .block b, cm, ind, h => by
      have := lines_block ind (us := []) (.one ((reads_sp ind).append (b := "{") (us := [punct '{'])
        rfl (.inl (starts_lit rfl))).line) (lines_csts hT b cm (ind + 4) h)
      simpa [Cst.lines, Cst.toAst, tokensOf, stmtToks] using this
  | .cond c b fl, cm, ind, h => by
      simp only [cstOk, Bool.and_eq_true] at h
      obtain ⟨hk, he⟩ := reads_kw hT ind (x := "if") (y := "if ") rfl ⟨by decide, by decide⟩
      have h1 := hk.code.cat (code_expr hT c ind false h.1) (.inr fun l hl => by
        obtain rfl := Option.some.inj hl; exact he)
      cases fl with
      | true =>
          have h2 := lines_csts hT b false 0 (by simpa using h.2)
          have h3 : Reads T (" " ++ inlineBlk false (linesL 0 b)) _ :=
            (reads_sp 1).append (reads_inlineBlk false h2) (.inr (ends_lit rfl))
          simpa [Cst.lines, Cst.toAst, tokensOf, stmtToks] using (h1.glue h3 (by
            simp [Starts, isWordChar])).lines
      | false =>
          have h2 := lines_csts hT b cm (ind + 4) (by simpa using h.2)
          have := lines_block ind (h1.glue (s := " {") (us := [punct '{']) rfl
            (starts_lit rfl)).lines h2
          simpa [Cst.lines, Cst.toAst, tokensOf, stmtToks] using this
  | .forLoop i c p b lay, cm, ind, h => by
      simp only [cstOk, Bool.and_eq_true] at h
      -- The two conditions on jumps say nothing of the text.
      replace h := h.1.1
      have := lines_for hT ind (cm := cm) (i := fun k => linesL k i) (p := fun k => linesL k p)
        (b := fun k => linesL k b) lay (fun k => lines_csts hT i _ k h.1.1.1)
        (reads_show hT c h.1.1.2) (lines_csts hT p false 0 h.1.2)
        (fun k => lines_csts hT b _ k h.2)
      rw [show (Cst.forLoop i c p b lay).lines ind = forLines ind (fun k => linesL k i)
        (fun k => linesL k p) (fun k => linesL k b) c.show lay by cases lay <;> rfl]
      simpa [Cst.toAst, tokensOf, stmtToks] using this
  | .funDef f ps rs b, cm, ind, h => by
      simp only [cstOk, Bool.and_eq_true] at h
      obtain ⟨hk, he⟩ := reads_kw hT ind (x := "function") (y := "function ") rfl
        ⟨by decide, by decide⟩
      have hr : Reads T (if rs.isEmpty then "" else " -> " ++ ", ".intercalate rs)
          (if rs.isEmpty then [] else punct '>' :: names rs) := by
        split
        · rfl
        · exact (show Reads T " -> " [punct '>'] from rfl).append (reads_commas (reads_names h.1.2))
            (.inr (ends_lit rfl))
      have h1 := (hk.append (reads_app (reads_name h.1.1.1) (reads_names h.1.1.2)) (.inr he)).append
        hr (.inl (by split <;> simp [Starts, isWordChar]))
      have := lines_block ind (.one h1.brace.line) (lines_csts hT b cm (ind + 4) h.2)
      simpa [Cst.lines, Cst.toAst, tokensOf, stmtToks, names] using this
  | .switch e n key arm fmt, cm, ind, h => by
      simp only [cstOk, Bool.and_eq_true, List.all_eq_true (l := List.range n)] at h
      obtain ⟨hk, he⟩ := reads_kw hT ind (x := "switch") (y := "switch ") rfl
        ⟨by decide, by decide⟩
      have h1 := (hk.code.cat (code_expr hT e ind false h.1.1.1) (.inr fun l hl => by
        obtain rfl := Option.some.inj hl; exact he)).lines (cm := cm)
      have h2 := Lines.flatMap (cm := cm) (js := List.range n) fun j hj =>
        have h := h.1.1.2 j hj
        lines_case (hd := "case " ++ (fmt j).key.show (key j))
          ((reads_kw hT 0 (x := "case") (y := "case ") rfl ⟨by decide, by decide⟩).1.append
            (reads_fmt h.1.2) (.inr (ends_append rfl))) ind h.1.1
          fun k => lines_csts hT (arm j) _ k h.2
      have h3 := lines_case (cm := cm) (reads_word hT (x := "default") ⟨by decide, by decide⟩) ind
        h.1.2 fun k => lines_csts hT (arm n) _ k h.2
      simpa [Cst.lines, Cst.toAst, tokensOf, stmtToks, caseToks_map, defaultToks] using
        (h1.append h2).append h3
  | .leave, cm, ind, h => by
      have := (reads_sp ind).append (reads_word hT (x := "leave") ⟨by decide, by decide⟩)
        (.inr (ends_sp ind))
      exact .one this.line
  | .trivia t, cm, ind, h => .one (line_trivia h ind)
  | .post g s c, cm, ind, h => by
      simp only [cstOk, Bool.and_eq_true] at h
      exact lines_post' g h.1.1 h.1.2 (lines_cst hT c cm ind h.2)
  | .flush c, cm, ind, h => (lines_cst hT c cm ind h).map fun l us hl => by
      split
      · exact hl
      · exact (line_sp_iff ind).2 (line_unindent hl)
/-- **A list's lines have the tokens of its Yul.** -/
theorem lines_csts (hT : TableOk T) : ∀ (cs : List Cst) (cm : Bool) (ind : Nat),
    cstsOk T cm cs = true → Lines T cm (linesL ind cs) (tokensOf (toAstL cs))
  | [], _, _, _ => .nil
  | c :: cs, cm, ind, h => by
      simp only [cstsOk, Bool.and_eq_true] at h
      rw [toAstL, tokensOf_append]
      exact (lines_cst hT c cm ind h.1).append (lines_csts hT cs cm ind h.2)
end

end Midfall.Proofs.Text
