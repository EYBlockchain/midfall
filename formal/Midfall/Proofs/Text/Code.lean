import Midfall.Proofs.Text.Stmts

/-!
# Midfall.Proofs.Text.Code: the lines of a contract, read group by group

## Purpose
The printed contract is a list of `SolLine`s (`Midfall.Gen.SolText`). This file says what the reader
of `Midfall.Spec.Text` makes of each kind: comments and empty lines leave nothing, a declaration is
read as the constant it declares, a fixed line stays as it is, and an assembly body is read as the
tokens of its tree, up to the line that closes it. Layer 6 (`Proofs`) of SPEC §5.3.

## Main definitions
* `Balanced`: tokens whose braces close each other.
* `code`: the lines of a part of a contract that `codeLines` keeps.
* `lineOk`, `Ok`: what `printable` asks of a line, of a part. `Decl`, `Decls`: a constant, a comment
  or an empty line.

## Main statements
* `balanced_block`: the braces of a tree's tokens close each other.
* `codeLines_solText`: the text of a contract is cut into its lines again.
* `readBody_asm`: an assembly body reads back as its tree.
* `readConsts_decls`: so do the constants of a section.
* `code_docL`, `code_cmtL`, `code_fixedL`: comments leave nothing, other fixed lines stay.
* `ok_of_printable`: what the generator's test gives.

## Proof strategy
`code` distributes over `++` (`code_append`), so each group is read by itself. `readBody` ends at
the first line `        }` at which no brace is open; before the body's end there is none, because
the tokens of the whole body are balanced and a closing brace would make the count negative
(`readBody_lines`). No statement evaluates the text of the documentation: that its lines tell solc
nothing is a part of the test.

## Assumptions
None.

## References
SPEC §9, "Text to tree"; PLAN §3 decisions 59 and 75; `docs/SKELETON.md` §10.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Text
open YulSemantics YulSemantics.EVM Midfall.Ir Midfall.Spec.Text Midfall.Gen
open Tok (ident punct)
variable {T : Table}

/-! ### Braces -/

/-- Tokens whose braces close each other: they change no count of open braces. -/
def Balanced (ts : List Tok) : Prop := ∀ d r, depth d (ts ++ r) = depth d r

/-- No token. -/
theorem Balanced.nil : Balanced [] := fun _ _ => rfl

/-- Balanced tokens, then balanced tokens. -/
theorem Balanced.append {a b : List Tok} (ha : Balanced a) (hb : Balanced b) : Balanced (a ++ b) :=
  fun d r => by rw [List.append_assoc, ha, hb]

/-- One token that is no brace. -/
theorem Balanced.cons {t : Tok} {b : List Tok} (h : t ≠ punct '{' ∧ t ≠ punct '}')
    (hb : Balanced b) : Balanced (t :: b) := fun d r => by
  rw [List.cons_append, depth.eq_5, hb]
  · exact h.1
  · exact fun _ => h.2
  · exact fun _ _ => h.2

/-- Balanced tokens between braces. -/
theorem Balanced.braces {b : List Tok} (hb : Balanced b) : Balanced (braces b) := fun d r => by
  simp [Spec.Text.braces, depth, hb (d + 1)]

/-- Balanced lists with commas between them. -/
theorem balanced_commas {ts : List (List Tok)} (h : ∀ t ∈ ts, Balanced t) :
    Balanced (commas ts) := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
      by_cases hts : ts = []
      · subst hts; simpa [commas] using h t (by simp)
      · rw [commas_cons t hts]
        exact (h t (by simp)).append (.cons (by simp) (ih fun u hu => h u (by simp [hu])))

/-- A name's token is no brace. -/
theorem nameTok_ne (x : String) : nameTok x ≠ punct '{' ∧ nameTok x ≠ punct '}' := by
  unfold nameTok; split <;> simp

/-- Names have no brace. -/
theorem balanced_names (xs : List String) : Balanced (names xs) :=
  balanced_commas fun t ht => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ht; exact .cons (nameTok_ne x) .nil

/-- Nor have the names on the left of `:=`. -/
theorem balanced_targets (xs : List String) : Balanced (targets xs) := by
  unfold targets; split
  · exact .cons (by simp) .nil
  · exact balanced_names xs

mutual
/-- The tokens of an expression are balanced: it has no brace. -/
theorem balanced_expr : ∀ e : Expr EVM.Op, Balanced (exprToks e)
  | .lit l => by cases l <;> exact .cons (by simp) .nil
  | .var x => .cons (nameTok_ne x) .nil
  | .builtin o as => .cons (by simp) (.append (.cons (by simp) (balanced_commas (balanced_args as)))
      (.cons (by simp) .nil))
  | .call f as => .cons (nameTok_ne f) (.append (.cons (by simp)
      (balanced_commas (balanced_args as))) (.cons (by simp) .nil))
/-- The same for each argument of a call. -/
theorem balanced_args : ∀ es : List (Expr EVM.Op), ∀ t ∈ argToks es, Balanced t
  | [], _, h => by simp [argToks] at h
  | e :: es, t, h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact balanced_expr e
      · exact balanced_args es t h
end

mutual
/-- **The tokens of a statement are balanced.** -/
theorem balanced_stmt : ∀ s : Stmt EVM.Op, Balanced (stmtToks s)
  | .block b => (balanced_block b).braces
  | .funDef f ps rs b => by
      refine .append (.append (.cons (by simp) (.cons (nameTok_ne f) (.cons (by simp)
        (balanced_names ps)))) (.cons (by simp) ?_)) (balanced_block b).braces
      split
      · exact .nil
      · exact .cons (by simp) (balanced_names rs)
  | .letDecl xs none => .cons (by simp) (balanced_targets xs)
  | .letDecl xs (some e) => .append (.cons (by simp) (balanced_targets xs))
      (.cons (by simp) (balanced_expr e))
  | .assign xs e => (balanced_targets xs).append (.cons (by simp) (balanced_expr e))
  | .cond c b => .append (.cons (by simp) (balanced_expr c)) (balanced_block b).braces
  | .switch c cs d => .append (.append (.cons (by simp) (balanced_expr c)) (balanced_cases cs))
      (balanced_default d)
  | .forLoop i c p b => .append (.append (.append (.cons (by simp) (balanced_block i).braces)
      (balanced_expr c)) (balanced_block p).braces) (balanced_block b).braces
  | .exprStmt e => balanced_expr e
  | .break | .continue | .leave => .cons (by simp) .nil
/-- The same for the statements of a block. -/
theorem balanced_block : ∀ b : Block EVM.Op, Balanced (tokensOf b)
  | [] => .nil
  | s :: ss => (balanced_stmt s).append (balanced_block ss)
/-- The same for the cases of a `switch`. -/
theorem balanced_cases : ∀ cs : List (Literal × Block EVM.Op), Balanced (caseToks cs)
  | [] => .nil
  | (l, b) :: cs => .append (.append (.cons (by simp) (balanced_expr (.lit l)))
      (balanced_block b).braces) (balanced_cases cs)
/-- The same for its default. -/
theorem balanced_default : ∀ d : Option (Block EVM.Op), Balanced (defaultToks d)
  | none => .nil
  | some b => .cons (by simp) (balanced_block b).braces
end

/-! ### The lines of a contract that say something -/

/-- What `codeLines` keeps of the lines of a contract. -/
def code (ls : List SolLine) : List (List Char) :=
  ((solLines ls).map fun l => dropComment l.toList).filter fun l => !l.all (· == ' ')

/-- The lines of a contract's parts, one after the other. -/
theorem code_append (a b : List SolLine) : code (a ++ b) = code a ++ code b := by
  simp [code, solLines]

/-- The first line, then the others. -/
theorem code_cons (l : SolLine) (ls : List SolLine) : code (l :: ls) = code [l] ++ code ls :=
  code_append [l] ls

/-- **The text of a contract is cut into its lines again.** -/
theorem codeLines_solText {ls : List SolLine} (h : ∀ l ∈ solLines ls, '\n' ∉ l.toList)
    (hne : solLines ls ≠ []) : codeLines (solText ls) = code ls := by
  have := List.splitOn_intercalate (x := '\n') (ls := (solLines ls).map String.toList)
    (by simpa using h) (by simpa using hne)
  rw [codeLines, solText, String.toList_intercalate, show "\n".toList = ['\n'] from rfl, this, code,
    List.map_map]
  rfl

/-- A line on which only spaces are left has no token. -/
theorem lex_blank {l : List Char} (h : l.all (· == ' ') = true) : lex T [] l = some [] := by
  have : l = List.replicate l.length ' ' :=
    List.eq_replicate_iff.2 ⟨rfl, fun c hc => by simpa using List.all_eq_true.1 h c hc⟩
  have h := lex_spaces (T := T) l.length []
  rw [List.append_nil, ← this] at h
  rw [h]; rfl

/-- Braces are counted from left to right. -/
theorem depth_append (d : Nat) (a b : List Tok) :
    depth d (a ++ b) = (depth d a).bind fun d => depth d b := by
  fun_induction depth d a <;> simp_all [depth]

/-- The lines of a body, then the line that closes it. -/
theorem readBody_lines {ls : List String} {ts : List Tok} (h : Lines T true ls ts)
    (rest : List (List Char)) (d : Nat) (hd : depth d ts = some 0) :
    readBody T d (((ls.map fun l => dropComment l.toList).filter fun l => !l.all (· == ' ')) ++
      "        }".toList :: rest) = some (ts, rest) := by
  induction h generalizing d with
  | nil =>
      obtain rfl : d = 0 := by simpa [depth] using hd
      simp [readBody]
  | @cons l ls ts us hl _ ih =>
      rw [List.map_cons, List.filter_cons]
      split
      · next hb =>
          rw [depth_append] at hd
          cases hd1 : depth d ts with
          | none => simp [hd1] at hd
          | some d1 =>
            have hne : ¬(d = 0 ∧ dropComment l.toList = "        }".toList) := by
              rintro ⟨rfl, h2⟩
              have h3 := hl.toks
              rw [h2, show lex T [] "        }".toList = some [punct '}'] from rfl] at h3
              rw [← Option.some.inj h3] at hd1
              simp [depth] at hd1
            have h1 := ih d1 (by simpa [hd1] using hd)
            rw [List.cons_append, readBody, ite_eq_right hne]
            simp only [hl.toks, hd1, h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      · next hb =>
          have h1 := hl.toks
          rw [lex_blank (by simpa using hb)] at h1
          obtain rfl := Option.some.inj h1
          exact ih d hd

/-- **An assembly body reads back as its tree.** -/
theorem readBody_asm (hT : TableOk T) {body : List Cst} (h : cstsOk T true body = true) (ind : Nat)
    (rest : List (List Char)) :
    readBody T 0 (code [.asm ind body] ++ "        }".toList :: rest) =
      some (tokensOf (toAstL body), rest) := by
  have := readBody_lines (lines_csts hT body true ind h) rest 0
    (by simpa [depth] using balanced_block (toAstL body) 0 [])
  simpa [code, solLines, SolLine.lines] using this

/-! ### Comments, blank lines, constants -/

/-- What `printable` asks of each line. -/
def lineOk (T : Table) : SolLine → Bool
  | .fixed s => isInert s.toList
  | .header name => solIdent name
  | .const c => constOk c
  | .asm _ body => cstsOk T true body

/-- Every line of `ls` passed. -/
def Ok (T : Table) (ls : List SolLine) : Prop := ∀ l ∈ ls, lineOk T l = true

/-- A contract passed when its parts did. -/
theorem Ok_append {a b : List SolLine} : Ok T (a ++ b) ↔ Ok T a ∧ Ok T b := by
  simp [Ok, or_imp, forall_and]

/-- The first line and the others passed. -/
theorem Ok_cons {l : SolLine} {ls : List SolLine} :
    Ok T (l :: ls) ↔ lineOk T l = true ∧ Ok T ls := by
  simp [Ok]

/-- A constant, a comment or an empty line. -/
def Decl : SolLine → Prop
  | .const _ => True
  | .fixed s => isInert s.toList = true → (dropComment s.toList).all (· == ' ') = true
  | _ => False

/-- A line of which only spaces are left is dropped. -/
theorem code_fixed_blank {s : String} (h : (dropComment s.toList).all (· == ' ') = true) :
    code [.fixed s] = [] := by simp [code, solLines, SolLine.lines, h]

/-- Spaces are spaces. -/
theorem all_replicate_sp (k : Nat) : (List.replicate k ' ').all (· == ' ') = true := by simp

/-- Spaces and two slashes. -/
theorem decl_slashes (k : Nat) (s : String) (t : List Char) (hs : s.toList = '/' :: '/' :: t) :
    Decl (.fixed (sp k ++ s)) := fun h => by
  have ht : (sp k ++ s).toList = List.replicate k ' ' ++ '/' :: '/' :: t := by
    rw [String.toList_append, sp, String.toList_ofList, hs]
  rw [ht] at h ⊢
  have hi : isInert t = true := by
    simp only [isInert, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.any_append, List.any_cons, Bool.or_eq_false_iff] at h ⊢
    exact ⟨h.1.2.2.2, fun hc => h.2 (hc.trans ⟨List.replicate k ' ' ++ ['/', '/'], [], by simp⟩)⟩
  rw [dropComment_append (by simp [List.mem_replicate]), dropComment.eq_1, ite_eq_left hi,
    List.append_nil]
  exact all_replicate_sp k

/-- The lines of `cmtL` are comments. -/
theorem decl_cmtL {k : Nat} {ls : List String} : ∀ l ∈ cmtL k ls, Decl l := by
  intro l hl
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hl
  unfold cmt; split
  · exact decl_slashes k _ [] rfl
  · exact decl_slashes k _ (' ' :: s.toList) (by simp)

/-- The lines of `docL` are comments. -/
theorem decl_docL {k : Nat} {ls : List String} : ∀ l ∈ docL k ls, Decl l := by
  intro l hl
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hl
  split
  · exact decl_slashes k _ ['/'] rfl
  · exact decl_slashes k _ ('/' :: ' ' :: s.toList) (by simp)

/-- An identifier, in a text outside the assembly. -/
theorem reads_ident {x : String} (h : solIdent x = true) : Reads [] x [ident x] := lex_ident h

/-- The text of a declaration up to the semicolon. -/
theorem reads_const {c : SolConst} (h : constOk c = true) :
    Reads [] (c.before ++ c.fmt.show c.val ++ ";") [ident "uint256", ident "internal",
      ident "constant", ident c.name, punct '=', .num c.val, punct ';'] := by
  simp only [constOk, Bool.and_eq_true] at h
  have hv : Reads [] (c.fmt.show c.val) [.num c.val] := by
    have h := h.1.1.2
    cases hf : c.fmt with
    | dec => exact lex_dec c.val
    | hex => exact reads_fmt (f := .hexEven) rfl
    | padded w => rw [hf] at h; exact reads_fmt h
  have h1 : Reads [] "    uint256 internal constant " [ident "uint256", ident "internal",
    ident "constant"] := rfl
  have he : ∀ k, Ends ("    uint256 internal constant " ++ sp k).toList := fun k => by
    cases k with
    | zero => exact ends_lit rfl
    | succ k => exact ends_append (by simp [sp, List.getLast?_replicate, isWordChar])
  have hs : ∀ k, Starts (sp k).toList := fun k => by
    cases k <;> simp [Starts, sp, List.replicate_succ, isWordChar]
  have h2 := ((h1.append (reads_sp (c.width - c.name.length)) (.inr (ends_lit rfl))).append
    (reads_ident h.1.1.1.1) (.inr (he _))).append (reads_sp c.after) (.inl (hs _))
  have h3 := (h2.append (b := "= ") (us := [punct '=']) rfl (.inl (starts_lit rfl))).append hv
    (.inr (ends_append rfl))
  exact h3.append (b := ";") (us := [punct ';']) rfl (.inl (starts_lit rfl))

/-- **A declaration is read back.** -/
theorem lex_const {c : SolConst} (h : constOk c = true) :
    code [.const c] = [dropComment (c.before ++ c.fmt.show c.val ++ ";" ++ c.trail).toList] ∧
    lex [] [] (dropComment (c.before ++ c.fmt.show c.val ++ ";" ++ c.trail).toList) =
      some [ident "uint256", ident "internal", ident "constant", ident c.name, punct '=',
        .num c.val, punct ';'] := by
  have h1 := reads_const h
  simp only [constOk, Bool.and_eq_true] at h
  rw [String.toList_append, dropComment_append h1.no_slash.1]
  constructor
  · rw [code, solLines, List.flatMap_singleton, SolLine.lines, List.map_singleton,
      String.toList_append, dropComment_append h1.no_slash.1]
    exact List.filter_eq_self.2 (by simpa using ⟨';', by simp, by decide⟩)
  · have := lex_append h1 (lex_blank h.2) (by simp) (.inl ?_)
    · simpa using this
    · intro c hc
      have := List.all_eq_true.1 h.2 c (List.mem_of_head? hc)
      obtain rfl : c = ' ' := by simpa using this
      rfl

/-- The header `contract NAME {`, a line of code. -/
theorem reads_header {name : String} (h : solIdent name = true) :
    Reads [] ("contract " ++ name ++ " {") [ident "contract", ident name, punct '{'] :=
  ((show Reads [] "contract " [ident "contract"] from rfl).append (reads_ident h)
    (.inr (ends_lit rfl))).brace

/-- **The constants of a section are read back**, whatever comments and empty lines are between. -/
theorem readConsts_decls {ls : List SolLine} (hd : ∀ l ∈ ls, Decl l) (h : Ok T ls)
    (rest : List (List Char)) : readConsts (code ls ++ rest) =
      (constTable ls ++ (readConsts rest).1, (readConsts rest).2) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      have ih := ih (fun m hm => hd m (by simp [hm])) (Ok_cons.1 h).2
      have hl := (Ok_cons.1 h).1
      have hd := hd l (by simp)
      rw [code_cons, List.append_assoc]
      cases l with
      | fixed s => rw [code_fixed_blank (hd hl)]; simpa [constTable] using ih
      | header | asm => exact hd.elim
      | const c =>
          obtain ⟨h1, h2⟩ := lex_const hl
          rw [h1, List.singleton_append, readConsts, h2]
          simp only [ih]; rfl

/-- The lines `want`, when they are there. -/
theorem expect_append (want : List String) (ls : List (List Char)) :
    expect want (want.map String.toList ++ ls) = some ls := by
  induction want with
  | nil => rfl
  | cons w want ih => simpa [expect] using ih

/-- Every line of a contract that passed is one line. -/
theorem one_line (hT : TableOk T) {ls : List SolLine} (h : Ok T ls) :
    ∀ l ∈ solLines ls, '\n' ∉ l.toList := by
  have hlines : ∀ {ls : List String} {ts : List Tok}, Lines T true ls ts →
      ∀ l ∈ ls, '\n' ∉ l.toList := fun h => by
    induction h with
    | nil => simp
    | cons h _ ih => simpa using ⟨h.one, ih⟩
  intro s hs
  obtain ⟨l, hl, hs⟩ := List.mem_flatMap.1 hs
  have h := h l hl
  cases l with
  | fixed t => obtain rfl := List.mem_singleton.1 hs; exact not_newline_of_inert h
  | header name =>
      obtain rfl := List.mem_singleton.1 hs
      exact (reads_header h).no_slash.2
  | const c =>
      obtain rfl := List.mem_singleton.1 hs
      rw [String.toList_append, List.mem_append, not_or]
      simp only [lineOk] at h
      refine ⟨(reads_const h).no_slash.2, ?_⟩
      simp only [constOk, Bool.and_eq_true] at h
      simpa using h.1.2
  | asm ind body => exact hlines (lines_csts hT body true ind h) s hs

/-- **What `printable` gives**: the table is one, every line passed, no constant is there twice or
    has the name of a word of Yul's. -/
theorem ok_of_printable {ls : List SolLine} (h : printable ls = true) :
    TableOk (readTable ls) ∧ Ok (readTable ls) ls ∧ (namesInScope (constTable ls)).Nodup ∧
      (constTable ls).all (fun c => !isReserved c.1) = true := by
  simp only [printable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hok : Ok (readTable ls) ls := fun l hl => by have := h.2 l hl; cases l <;> exact this
  have hres : ∀ p ∈ constTable ls, isReserved p.1 = false := fun p hp => by
    obtain ⟨l, hl, hp⟩ := List.mem_filterMap.1 hp
    cases l with
    | const c =>
        obtain rfl := Option.some.inj hp
        have := hok _ hl
        simp only [lineOk, constOk, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact this.1.1.1.2
    | fixed | header | asm => simp at hp
  refine ⟨fun x hx => ?_, hok, h.1, List.all_eq_true.2 fun p hp => by simp [hres p hp]⟩
  have hne : ∀ y, isReserved y = false → (x == y) = false := fun y hy => by
    rw [beq_eq_false_iff_ne]; rintro rfl; simp [hx] at hy
  rw [readTable, asmTable, List.lookup_cons, hne "true" (by decide), List.lookup_cons,
    hne "false" (by decide), List.lookup_eq_none_iff]
  intro p hp
  rw [bne, hne p.1 (hres p hp)]; rfl

/-- Nothing after them. -/
theorem expect_self (want : List String) : expect want (want.map String.toList) = some [] := by
  simpa using expect_append want []

/-! ### Parts of a contract -/

/-- Declarations, comments and empty lines only. -/
def Decls (ls : List SolLine) : Prop := ∀ l ∈ ls, Decl l

/-- Two parts of a section. -/
theorem Decls_append {a b : List SolLine} : Decls (a ++ b) ↔ Decls a ∧ Decls b := by
  simp [Decls, or_imp, forall_and]
/-- The first line and the others. -/
theorem Decls_cons {l : SolLine} {ls : List SolLine} : Decls (l :: ls) ↔ Decl l ∧ Decls ls := by
  simp [Decls]
/-- No line. -/
theorem Decls_nil : Decls [] := by simp [Decls]
/-- A constant. -/
theorem decl_const (c : SolConst) : Decl (.const c) := trivial
/-- The empty line. -/
theorem decl_blank : Decl blankLine := fun _ => rfl

/-- The constants of two parts. -/
theorem constTable_append (a b : List SolLine) :
    constTable (a ++ b) = constTable a ++ constTable b := List.filterMap_append
/-- Documentation declares nothing. -/
theorem constTable_docL (k : Nat) (ls : List String) : constTable (docL k ls) = [] := by
  simp [constTable, docL]
/-- Comments declare nothing. -/
theorem constTable_cmtL (k : Nat) (ls : List String) : constTable (cmtL k ls) = [] := by
  simp [constTable, cmtL]
/-- Fixed lines declare nothing. -/
theorem constTable_fixedL (ls : List String) : constTable (fixedL ls) = [] := by
  simp [constTable, fixedL]

/-- Comments leave nothing. -/
theorem code_comments {ls : List SolLine} (hd : Decls ls) (hc : constTable ls = []) (h : Ok T ls) :
    code ls = [] := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      obtain ⟨h1, h2⟩ := Ok_cons.1 h
      obtain ⟨d1, d2⟩ := Decls_cons.1 hd
      cases l with
      | fixed s => rw [code_cons, code_fixed_blank (d1 h1), ih d2 hc h2]; rfl
      | header | asm => exact d1.elim
      | const c => simp [constTable] at hc

/-- Documentation leaves nothing. -/
theorem code_docL {k : Nat} {ls : List String} (h : Ok T (docL k ls)) : code (docL k ls) = [] :=
  code_comments decl_docL (constTable_docL k ls) h
/-- Comment lines leave nothing. -/
theorem code_cmtL {k : Nat} {ls : List String} (h : Ok T (cmtL k ls)) : code (cmtL k ls) = [] :=
  code_comments decl_cmtL (constTable_cmtL k ls) h

/-- Lines without a comment stay as they are. -/
theorem code_fixedL {ls : List String} (h : ls.all (fun s => !s.toList.contains '/' &&
    !s.toList.all (· == ' ')) = true) : code (fixedL ls) = ls.map String.toList := by
  induction ls with
  | nil => rfl
  | cons s ls ih =>
      simp only [List.all_cons, Bool.and_eq_true (_ && _)] at h
      rw [show fixedL (s :: ls) = .fixed s :: fixedL ls from rfl, code_cons, ih h.2]
      have h := h.1
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at h
      simp [code, solLines, SolLine.lines, dropComment_id h.1, h.2]

end Midfall.Proofs.Text
