import Midfall.Spec.Text

/-!
# Midfall.Proofs.Text.Grammar: a parser for the tokens of a tree; expressions and names

## Purpose
The trusted reader (`Midfall.Spec.Text`) has no parser: it compares the tokens of a text with those
a tree is written with (`tokensOf`). Then one question is left: could the same tokens be written
for another tree? `Unique.lean` proves that they cannot. The proof needs a parser, which is here,
with the half of the proof about expressions and names. **Nobody has to believe the parser**: the
theorems of `Unique.lean` do not mention it. Layer: text (SPEC §9).

## Main definitions
* `pExpr`, `pNames`, `pStmt`, `pBlock`, …: the parser. Each function takes the tokens from the
  left and returns what it read and the tokens that are left. The number is the depth to which it
  may call itself; the theorems hold from some number on.
* `Clean`: the tokens have no `?`. `tokensOf` writes that sign where a tree has something that no
  text can say, such as a variable with the name `add`; two such trees can have the same tokens.

## Main statements
* `pExpr_toks`: the parser returns the expression whose tokens it is given.
* `pNames_names`: the same for a list of names.

## Proof strategy
Induction on the tree, with any tokens behind it. What stands behind matters at one place: after a
name, `(` would open arguments (`NoArgs`). No token of a statement or a block starts so.

## Assumptions
None.

## References
SPEC §9, "Text to tree"; PLAN §3 decision 102. The grammar is Yul's: the Solidity documentation,
"Yul", "Specification of Yul".
-/
set_option autoImplicit false

namespace Midfall.Proofs.Text.Unique
open YulSemantics YulSemantics.EVM Midfall.Spec.Text
open Midfall.Spec.Text.Tok (ident num punct)

/-! ### The parser -/

/-- A built-in is the one that its name names. -/
theorem parse_opName (o : EVM.Op) : EVM.parse (EVM.opName o) = some o := by cases o <;> rfl
/-- No built-in has the name of a keyword. -/
theorem opName_keyword (o : EVM.Op) : keywords.contains (EVM.opName o) = false := by
  cases o <;> decide +kernel

/-- The expression that a name followed by arguments is. -/
def applied (x : String) (as : List (Expr EVM.Op)) : Expr EVM.Op :=
  match EVM.parse x with
  | some o => .builtin o as
  | none => .call x as

mutual
/-- Read an expression at the start of the tokens; the tokens after it. -/
def pExpr : Nat → List Tok → Option (Expr EVM.Op × List Tok)
  | _ + 1, num k :: ts => some (.lit (.number k), ts)
  | n + 1, ident x :: punct '(' :: ts => (pArgs n ts).map fun q => (applied x q.1, q.2)
  | _ + 1, ident x :: ts => some (.var x, ts)
  | _, _ => none
/-- Read arguments and the `)` after them. -/
def pArgs : Nat → List Tok → Option (List (Expr EVM.Op) × List Tok)
  | _ + 1, punct ')' :: ts => some ([], ts)
  | n + 1, ts => (pExpr n ts).bind fun q => (pMore n q.2).map fun q' => (q.1 :: q'.1, q'.2)
  | _, _ => none
/-- Read the arguments after the first, each behind a comma, and the `)`. -/
def pMore : Nat → List Tok → Option (List (Expr EVM.Op) × List Tok)
  | _ + 1, punct ')' :: ts => some ([], ts)
  | n + 1, punct ',' :: ts =>
      (pExpr n ts).bind fun q => (pMore n q.2).map fun q' => (q.1 :: q'.1, q'.2)
  | _, _ => none
end

/-- Read names with commas between them; there may be none. -/
def pNames : List Tok → List String × List Tok
  | ident x :: punct ',' :: ts => let q := pNames ts; (x :: q.1, q.2)
  | ident x :: ts => ([x], ts)
  | ts => ([], ts)

mutual
/-- Read a statement. Names, then `:=`, start an assignment. -/
def pStmt : Nat → List Tok → Option (Stmt EVM.Op × List Tok)
  | n + 1, punct '{' :: ts => (pBlock n ts).map fun q => (.block q.1, q.2)
  | n + 1, ident "function" :: ident f :: punct '(' :: ts =>
      match pNames ts with
      | (ps, punct ')' :: punct '>' :: ts) =>
          match pNames ts with
          | (rs, punct '{' :: ts) => (pBlock n ts).map fun q => (.funDef f ps rs q.1, q.2)
          | _ => none
      | (ps, punct ')' :: punct '{' :: ts) => (pBlock n ts).map fun q => (.funDef f ps [] q.1, q.2)
      | _ => none
  | n + 1, ident "let" :: ts =>
      match pNames ts with
      | (xs, punct ':' :: ts) => (pExpr n ts).map fun q => (.letDecl xs (some q.1), q.2)
      | (xs, ts) => some (.letDecl xs none, ts)
  | n + 1, ident "if" :: ts => (pExpr n ts).bind fun q => (pBraces n q.2).map fun q' =>
      (.cond q.1 q'.1, q'.2)
  | n + 1, ident "switch" :: ts => (pExpr n ts).bind fun q => (pCases n q.2).map fun q' =>
      (.switch q.1 q'.1.1 q'.1.2, q'.2)
  | n + 1, ident "for" :: ts => (pBraces n ts).bind fun i => (pExpr n i.2).bind fun c =>
      (pBraces n c.2).bind fun p => (pBraces n p.2).map fun b => (.forLoop i.1 c.1 p.1 b.1, b.2)
  | _ + 1, ident "break" :: ts => some (.break, ts)
  | _ + 1, ident "continue" :: ts => some (.continue, ts)
  | _ + 1, ident "leave" :: ts => some (.leave, ts)
  | n + 1, ts => match pNames ts with
      | (xs, punct ':' :: ts) => (pExpr n ts).map fun q => (.assign xs q.1, q.2)
      | _ => (pExpr n ts).map fun q => (.exprStmt q.1, q.2)
  | 0, _ => none
/-- Read a block with its braces. -/
def pBraces : Nat → List Tok → Option (Block EVM.Op × List Tok)
  | n + 1, punct '{' :: ts => pBlock n ts
  | _, _ => none
/-- Read statements and the `}` after them. -/
def pBlock : Nat → List Tok → Option (Block EVM.Op × List Tok)
  | _ + 1, punct '}' :: ts => some ([], ts)
  | n + 1, ts => (pStmt n ts).bind fun q => (pBlock n q.2).map fun q' => (q.1 :: q'.1, q'.2)
  | _, _ => none
/-- Read the cases of a `switch` and its default. -/
def pCases : Nat → List Tok →
    Option ((List (Literal × Block EVM.Op) × Option (Block EVM.Op)) × List Tok)
  | n + 1, ident "case" :: num k :: ts => (pBraces n ts).bind fun b => (pCases n b.2).map fun q =>
      (((.number k, b.1) :: q.1.1, q.1.2), q.2)
  | n + 1, ident "default" :: ts => (pBraces n ts).map fun b => (([], some b.1), b.2)
  | _ + 1, ts => some (([], none), ts)
  | 0, _ => none
end

/-! ### Reading back -/

/-- The tokens have no `?`, which `tokensOf` puts where a tree has something no text can say. -/
abbrev Clean (ts : List Tok) : Prop := punct '?' ∉ ts

/-- The tokens after an expression do not open arguments. -/
def NoArgs (r : List Tok) : Prop := ∀ ts, r ≠ punct '(' :: ts

/-- The tokens after a statement do not continue it. -/
def Follows (r : List Tok) : Prop := ∀ t ts, r = t :: ts →
  t ∉ [punct '(', punct ',', punct ':', ident "case", ident "default"]

/-- The token of a name that a text can say is the name, and the name is not reserved. -/
theorem reserved_of_clean {x : String} (h : Clean [nameTok x]) :
    isReserved x = false ∧ nameTok x = ident x := by
  unfold nameTok at *
  cases hx : isReserved x with
  | false => simp
  | true => simp [Clean, hx] at h

/-- A name that is not reserved names no built-in. -/
theorem parse_none {x : String} (h : isReserved x = false) : EVM.parse x = none := by
  simp only [isReserved, Bool.or_eq_false_iff] at h
  simpa using h.2

/-- What an expression starts with: a number, or a name that is no keyword. -/
theorem expr_head {e : Expr EVM.Op} (h : Clean (exprToks e)) :
    (∃ k l, exprToks e = num k :: l) ∨
      ∃ x l, exprToks e = ident x :: l ∧ keywords.contains x = false := by
  cases e with
  | lit l => cases l with
    | number k => exact .inl ⟨k, [], rfl⟩
    | bool b => exact absurd h (by simp [exprToks, Clean])
    | string b => exact absurd h (by simp [exprToks, Clean])
  | var x =>
    obtain ⟨h1, h2⟩ := reserved_of_clean (by simpa [exprToks] using h)
    simp only [isReserved, Bool.or_eq_false_iff] at h1
    exact .inr ⟨x, [], by rw [exprToks, h2], h1.1⟩
  | builtin o as => exact .inr ⟨_, _, rfl, opName_keyword o⟩
  | call f as =>
    obtain ⟨h1, h2⟩ := reserved_of_clean (x := f) (by
      simp only [exprToks, Clean, List.cons_append, List.mem_cons, not_or] at h
      simpa [Clean] using h.1)
    simp only [isReserved, Bool.or_eq_false_iff] at h1
    exact .inr ⟨f, _, by rw [exprToks, h2]; rfl, h1.1⟩

/-- The arguments after the first, each with the comma before it. -/
def more (as : List (Expr EVM.Op)) : List Tok := as.flatMap fun e => punct ',' :: exprToks e

/-- `commas`, with each comma before its item. -/
theorem commas_cons (t : List Tok) (ts : List (List Tok)) :
    commas (t :: ts) = t ++ ts.flatMap (punct ',' :: ·) := by
  induction ts generalizing t with
  | nil => simp [commas]
  | cons u us ih =>
    have := ih u
    simp only [commas] at this ⊢
    rw [List.intercalate_cons_cons, this]
    simp

/-- `argToks` is a map. -/
theorem argToks_eq (as : List (Expr EVM.Op)) : argToks as = as.map exprToks := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [argToks, ih]; rfl

/-- Arguments are the first, then the others behind commas. -/
theorem args_cons (e : Expr EVM.Op) (as : List (Expr EVM.Op)) :
    commas (argToks (e :: as)) = exprToks e ++ more as := by
  rw [argToks, commas_cons, argToks_eq, List.flatMap_map]; rfl

mutual
/-- **An expression's tokens are read back as the expression.** -/
theorem pExpr_toks : ∀ e : Expr EVM.Op, Clean (exprToks e) →
    ∃ N, ∀ n ≥ N, ∀ r, NoArgs r → pExpr n (exprToks e ++ r) = some (e, r)
  | .lit (.number k), _ => ⟨1, fun n hn r _ => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl⟩
  | .lit (.bool _), h => absurd h (by simp [exprToks, Clean])
  | .lit (.string _), h => absurd h (by simp [exprToks, Clean])
  | .var x, h => ⟨1, fun n hn r hr => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨-, h2⟩ := reserved_of_clean (by simpa [exprToks] using h)
      rw [exprToks, h2, List.singleton_append]
      cases r with
      | nil => rfl
      | cons t ts => rw [pExpr]; intro ts' h'; exact hr ts' h'⟩
  | .builtin o as, h => by
      obtain ⟨N, hN⟩ := pArgs_toks as (by
        simp only [exprToks, Clean, List.cons_append, List.mem_cons, List.mem_append, not_or] at h
        exact h.2.2.1)
      refine ⟨N + 1, fun n hn r _ => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [exprToks, List.cons_append, List.append_assoc, List.nil_append]
      rw [← Nat.add_assoc, pExpr, hN _ (Nat.le_add_left _ _)]
      simp [applied, parse_opName]
  | .call f as, h => by
      simp only [exprToks, Clean, List.cons_append, List.mem_cons, List.mem_append, not_or] at h
      obtain ⟨N, hN⟩ := pArgs_toks as h.2.2.1
      obtain ⟨h1, h2⟩ := reserved_of_clean (x := f) (by simpa [Clean] using h.1)
      refine ⟨N + 1, fun n hn r _ => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [exprToks, h2, List.cons_append, List.append_assoc, List.nil_append]
      rw [← Nat.add_assoc, pExpr, hN _ (Nat.le_add_left _ _)]
      simp [applied, parse_none h1]
/-- So are the tokens of arguments, -/
theorem pArgs_toks : ∀ as : List (Expr EVM.Op), Clean (commas (argToks as)) →
    ∃ N, ∀ n ≥ N, ∀ r, pArgs n (commas (argToks as) ++ punct ')' :: r) = some (as, r)
  | [], _ => ⟨1, fun n hn r => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl⟩
  | e :: as, h => by
      rw [args_cons, Clean, List.mem_append, not_or] at h
      obtain ⟨N, hN⟩ := pExpr_toks e h.1
      obtain ⟨M, hM⟩ := pMore_toks as h.2
      refine ⟨N + M + 1, fun n hn r => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hr : NoArgs (more as ++ punct ')' :: r) := by
        intro ts h'; cases as <;> simp [more] at h'
      rw [args_cons, List.append_assoc, ← Nat.add_assoc, pArgs]
      · rw [hN _ (by omega) _ hr, Option.bind_some, hM _ (by omega)]; rfl
      · intro ts h'
        rcases expr_head h.1 with ⟨k, l, h3⟩ | ⟨x, l, h3, -⟩ <;> simp [h3] at h'
/-- and of the arguments after the first. -/
theorem pMore_toks : ∀ as : List (Expr EVM.Op), Clean (more as) →
    ∃ N, ∀ n ≥ N, ∀ r, pMore n (more as ++ punct ')' :: r) = some (as, r)
  | [], _ => ⟨1, fun n hn r => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl⟩
  | e :: as, h => by
      have hm : more (e :: as) = punct ',' :: exprToks e ++ more as := by simp [more]
      rw [hm, Clean, List.mem_append, not_or, List.mem_cons, not_or] at h
      obtain ⟨N, hN⟩ := pExpr_toks e h.1.2
      obtain ⟨M, hM⟩ := pMore_toks as h.2
      refine ⟨N + M + 1, fun n hn r => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hr : NoArgs (more as ++ punct ')' :: r) := by
        intro ts h'; cases as <;> simp [more] at h'
      rw [hm, List.append_assoc, List.cons_append, ← Nat.add_assoc, pMore,
        hN _ (by omega) _ hr, Option.bind_some, hM _ (by omega)]
      rfl
end

/-! ### Names -/

/-- The first of at least two names, a comma, the others. -/
theorem names_two (x y : String) (xs : List String) :
    names (x :: y :: xs) = nameTok x :: punct ',' :: names (y :: xs) := by
  simp [names, commas, List.intercalate_cons_cons]

/-- Names are read back, when no comma follows; and when there are none, no name follows. -/
theorem pNames_names : ∀ xs : List String, Clean (names xs) → ∀ r,
    (∀ ts, r ≠ punct ',' :: ts) → (xs = [] → ∀ x ts, r ≠ ident x :: ts) →
    pNames (names xs ++ r) = (xs, r)
  | [], _, r, _, h => by
      have : names [] = [] := rfl
      rw [this, List.nil_append]
      rw [pNames]
      · exact fun x ts h' => h rfl x _ h'
      · exact fun x ts h' => h rfl x ts h'
  | [x], h, r, hr, _ => by
      have h1 : names [x] = [nameTok x] := by simp [names, commas]
      rw [h1] at h ⊢
      rw [(reserved_of_clean h).2, List.singleton_append, pNames]
      exact fun ts h' => hr ts h'
  | x :: y :: xs, h, r, hr, _ => by
      rw [names_two] at h ⊢
      simp only [Clean, List.mem_cons, not_or] at h
      rw [(reserved_of_clean (x := x) (by simpa [Clean] using h.1)).2, List.cons_append,
        List.cons_append, pNames, pNames_names (y :: xs) h.2.2 r hr (by simp)]

/-- The targets of a `let` or an assignment that a text can say are names, at least one. -/
theorem targets_clean {xs : List String} (h : Clean (targets xs)) :
    xs ≠ [] ∧ targets xs = names xs := by
  cases xs with
  | nil => exact absurd h (by simp [targets, Clean])
  | cons x xs => exact ⟨by simp, by simp [targets]⟩

/-- The tokens `names` writes for at least one name start with that name. -/
theorem names_head {xs : List String} (h : Clean (names xs)) (h0 : xs ≠ []) :
    ∃ x l, names xs = ident x :: l ∧ keywords.contains x = false := by
  match xs with
  | [] => exact absurd rfl h0
  | [x] =>
    have h1 : names [x] = [nameTok x] := by simp [names, commas]
    rw [h1] at h
    obtain ⟨h2, h3⟩ := reserved_of_clean h
    simp only [isReserved, Bool.or_eq_false_iff] at h2
    exact ⟨x, [], by rw [h1, h3], h2.1⟩
  | x :: y :: xs =>
    rw [names_two] at h
    simp only [Clean, List.mem_cons, not_or] at h
    obtain ⟨h2, h3⟩ := reserved_of_clean (x := x) (by simpa [Clean] using h.1)
    simp only [isReserved, Bool.or_eq_false_iff] at h2
    exact ⟨x, _, by rw [names_two, h3], h2.1⟩

end Midfall.Proofs.Text.Unique
