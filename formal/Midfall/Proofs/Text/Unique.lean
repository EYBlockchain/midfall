import Midfall.Proofs.Text.Grammar
import Midfall.Proofs.Text.Stage

/-!
# Midfall.Proofs.Text.Unique: a text is the text of one tree only

## Purpose
`PrintedText` says that the generated text has the tokens of the trees `A.headGuard` and `A.main`,
of which the other theorems speak. This file adds that **no other tree has these tokens**. So
whoever reads the text by Yul's grammar, as solc does, reads the trees that are verified. The same
holds of any text that the trusted reader accepts, such as the file of the Rust generator: equal
tokens, equal trees. Layer: text (SPEC §9).

## Main definitions
* `Reads`, `ReadsCases`: the parser returns the block, the cases, whose tokens it is given.

## Main statements
* `tokensOf_inj`: two trees with the same tokens are equal, when the tokens have no `?`.
* `lex_clean`, `readVerifier_clean`: tokens that come from a text have none.
* `tree_unique`: an assembly block that the reader accepts is the text of at most one tree.
* `gen_onlyTrees`: in the text of a generated verifier, the first block is the text of
  `A.headGuard` and of no other tree; the second, of `A.main` and of no other.

## Proof strategy
If a parser returns the tree from its tokens, the tokens determine the tree. `pStmt_toks` proves
this by induction on the tree, with any tokens behind the statement that do not continue it
(`Follows`): `(`, `,`, `:=`, `case` and `default`. A statement never starts with one of these
(`stmt_head`), so the statements of a block are separated although nothing stands between them.

## Assumptions
None. That solc reads tokens and grammar as these files do is trusted (`Midfall.Spec.Text`).

## Not covered
The key contract needs nothing more: `readKey` compares the tokens with those of one tree,
`keyConstructor`, and `tree_unique` applies.

## References
SPEC §9, "Text to tree"; PLAN §3 decision 106.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Text.Unique
open YulSemantics YulSemantics.EVM Midfall.Spec Midfall.Spec.Text
open Midfall.Spec.Text.Tok (ident num punct)

/-! ### Statements -/

/-- What does not continue a statement does not open arguments. -/
theorem Follows.noArgs {r : List Tok} (h : Follows r) : NoArgs r :=
  fun ts h' => h _ ts h' (by simp)

/-- `Follows` looks at the first token only. -/
theorem Follows.of_head {t : Tok} {ts : List Tok}
    (h : t ∉ [punct '(', punct ',', punct ':', ident "case", ident "default"]) :
    Follows (t :: ts) := by
  rintro _ _ ⟨⟩; exact h

/-- After the names at the start of an expression there is no `:=`. -/
theorem pNames_expr {e : Expr EVM.Op} (h : Clean (exprToks e)) {r : List Tok} (hr : Follows r)
    (xs : List String) (ts : List Tok) : pNames (exprToks e ++ r) ≠ (xs, punct ':' :: ts) := by
  cases e with
  | lit l => cases l with
    | number k => simp [exprToks, pNames]
    | bool b => exact absurd h (by simp [exprToks, Clean])
    | string b => exact absurd h (by simp [exprToks, Clean])
  | var x =>
    obtain ⟨-, h2⟩ := reserved_of_clean (by simpa [exprToks] using h)
    rw [exprToks, h2, List.singleton_append, pNames]
    · intro h'; exact hr _ ts (Prod.mk.inj h').2 (by simp)
    · intro ts h'; exact hr _ ts h' (by simp)
  | builtin o as => simp [exprToks, pNames]
  | call f as =>
    simp only [exprToks, Clean, List.cons_append, List.mem_cons, not_or] at h
    rw [exprToks, (reserved_of_clean (x := f) (by simpa [Clean] using h.1)).2]
    simp [pNames]

/-- What a statement starts with. -/
theorem stmt_head {s : Stmt EVM.Op} (h : Clean (stmtToks s)) :
    ∃ t l, stmtToks s = t :: l ∧ t ≠ punct '}' ∧
      t ∉ [punct '(', punct ',', punct ':', ident "case", ident "default"] := by
  have key : ∀ x : String, keywords.contains x = false →
      ident x ∉ [punct '(', punct ',', punct ':', ident "case", ident "default"] := by
    intro x hx
    simp only [keywords, List.contains_eq_mem, List.mem_cons, not_or, decide_eq_false_iff_not] at hx
    simp [hx]
  cases s with
  | block b => exact ⟨_, _, rfl, by simp, by simp⟩
  | funDef f ps rs b => exact ⟨_, _, rfl, by simp, by simp⟩
  | letDecl xs v => cases v <;> exact ⟨_, _, rfl, by simp, by simp⟩
  | assign xs e =>
    rw [stmtToks, Clean, List.mem_append, not_or] at h
    obtain ⟨h0, h1⟩ := targets_clean h.1
    obtain ⟨x, l, h2, h3⟩ := names_head (h1 ▸ h.1) h0
    exact ⟨_, _, by rw [stmtToks, h1, h2]; rfl, by simp, key x h3⟩
  | cond c b => exact ⟨_, _, rfl, by simp, by simp⟩
  | «switch» c cs d => exact ⟨_, _, rfl, by simp, by simp⟩
  | forLoop i c q b => exact ⟨_, _, rfl, by simp, by simp⟩
  | exprStmt e =>
    rcases expr_head (e := e) (by simpa [stmtToks] using h) with ⟨k, l, h1⟩ | ⟨x, l, h1, h2⟩
    · exact ⟨_, _, by rw [stmtToks, h1], by simp, by simp⟩
    · exact ⟨_, _, by rw [stmtToks, h1], by simp, key x h2⟩
  | «break» => exact ⟨_, _, rfl, by simp, by simp⟩
  | «continue» => exact ⟨_, _, rfl, by simp, by simp⟩
  | «leave» => exact ⟨_, _, rfl, by simp, by simp⟩

/-- A statement that starts with a number or with a name that is no keyword is an assignment or an
    expression. -/
theorem pStmt_other {t : Tok} {ts : List Tok}
    (h : (∃ k, t = num k) ∨ ∃ x, t = ident x ∧ keywords.contains x = false) (n : Nat) :
    pStmt (n + 1) (t :: ts) = match pNames (t :: ts) with
      | (xs, punct ':' :: ts) => (pExpr n ts).map fun q => (.assign xs q.1, q.2)
      | _ => (pExpr n (t :: ts)).map fun q => (.exprStmt q.1, q.2) := by
  rcases h with ⟨k, rfl⟩ | ⟨x, rfl, hx⟩
  · rw [pStmt] <;> first | rfl | simp
  · simp only [keywords, List.contains_eq_mem, List.mem_cons, not_or, decide_eq_false_iff_not] at hx
    rw [pStmt] <;> first | rfl | simp [hx]

/-- A block of statements is read back; the next theorem proves it of all blocks. -/
def Reads (b : Block EVM.Op) : Prop :=
  ∃ N, ∀ n ≥ N, ∀ r, pBlock n (tokensOf b ++ punct '}' :: r) = some (b, r)

/-- A block that is read back is read back with its braces. -/
theorem Reads.braces {b : Block EVM.Op} (h : Reads b) :
    ∃ N, ∀ n ≥ N, ∀ r, pBraces n (braces (tokensOf b) ++ r) = some (b, r) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun n hn r => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Spec.Text.braces, List.cons_append, List.append_assoc, List.nil_append]
  rw [← Nat.add_assoc, pBraces, hN _ (Nat.le_add_left _ _)]

/-- Braces add no `?`. -/
theorem clean_braces {ts : List Tok} : Clean (braces ts) ↔ Clean ts := by
  simp [Clean, Spec.Text.braces]

/-- The tokens after a statement of a block do not continue it. -/
theorem follows_block {b : Block EVM.Op} (h : Clean (tokensOf b)) (r : List Tok) :
    Follows (tokensOf b ++ punct '}' :: r) := by
  cases b with
  | nil => exact Follows.of_head (by simp)
  | cons s ss =>
    rw [tokensOf, Clean, List.mem_append, not_or] at h
    obtain ⟨t, l, h1, -, h2⟩ := stmt_head h.1
    rw [tokensOf, h1]; exact Follows.of_head h2

/-- A brace does not open arguments. -/
theorem noArgs_braces (ts r : List Tok) : NoArgs (braces ts ++ r) := by
  intro ts' h; simp [Spec.Text.braces] at h

/-- The cases of a `switch`, and its default, are read back. -/
def ReadsCases (cs : List (Literal × Block EVM.Op)) (d : Option (Block EVM.Op)) : Prop :=
  ∃ N, ∀ n ≥ N, ∀ r, Follows r → pCases n (caseToks cs ++ (defaultToks d ++ r)) = some ((cs, d), r)

/-- No case and no default are read back. -/
theorem reads_none : ReadsCases [] none := ⟨1, fun n hn r hr => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [caseToks, defaultToks, List.nil_append]
  rw [pCases]
  · exact fun k ts h => hr _ _ h (by simp)
  · exact fun ts h => hr _ _ h (by simp)⟩

/-- A default alone is read back. -/
theorem reads_some {b : Block EVM.Op} (h : Reads b) : ReadsCases [] (some b) := by
  obtain ⟨N, hN⟩ := h.braces
  refine ⟨N + 1, fun n hn r _ => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [caseToks, defaultToks, List.nil_append, List.cons_append]
  rw [← Nat.add_assoc, pCases, hN _ (Nat.le_add_left _ _)]; rfl

/-- What stands behind the value of a `switch` does not open arguments. -/
theorem noArgs_cases (cs : List (Literal × Block EVM.Op)) (d : Option (Block EVM.Op))
    {r : List Tok} (hr : Follows r) : NoArgs (caseToks cs ++ (defaultToks d ++ r)) := by
  intro ts h
  cases cs with
  | cons c cs => obtain ⟨l, b⟩ := c; simp [caseToks] at h
  | nil => cases d with
    | none => exact hr.noArgs ts (by simpa [caseToks, defaultToks] using h)
    | some b => simp [caseToks, defaultToks] at h

mutual
/-- **A statement's tokens are read back as the statement**, -/
theorem pStmt_toks : ∀ s : Stmt EVM.Op, Clean (stmtToks s) →
    ∃ N, ∀ n ≥ N, ∀ r, Follows r → pStmt n (stmtToks s ++ r) = some (s, r)
  | .block b, h => by
      obtain ⟨N, hN⟩ := pBlock_toks b (clean_braces.1 (by simpa [stmtToks] using h))
      refine ⟨N + 1, fun n hn r _ => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [stmtToks, Spec.Text.braces, List.cons_append, List.append_assoc, List.nil_append]
      rw [← Nat.add_assoc, pStmt, hN _ (Nat.le_add_left _ _)]; rfl
  | .funDef f ps rs b, h => by
      simp only [stmtToks, Clean, List.cons_append, List.mem_cons, List.mem_append, not_or] at h
      obtain ⟨-, hf, -, ⟨hp, -, hrs⟩, hb⟩ := h
      obtain ⟨N, hN⟩ := pBlock_toks b (clean_braces.1 hb)
      refine ⟨N + 1, fun n hn r _ => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h1 := (reserved_of_clean (x := f) (by simpa [Clean] using hf)).2
      cases rs with
      | nil =>
        simp only [stmtToks, h1, Spec.Text.braces, List.cons_append, List.append_assoc,
          List.nil_append, List.isEmpty_nil, ite_true]
        rw [← Nat.add_assoc, pStmt, pNames_names ps hp _ (by simp) (by simp)]
        simp only
        rw [hN _ (Nat.le_add_left _ _)]; rfl
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.mem_cons, not_or] at hrs
        simp only [stmtToks, h1, Spec.Text.braces, List.cons_append, List.append_assoc,
          List.nil_append, List.isEmpty_cons, Bool.false_eq_true, ite_false]
        rw [← Nat.add_assoc, pStmt, pNames_names ps hp _ (by simp) (by simp)]
        simp only
        rw [pNames_names (x :: xs) hrs.2 _ (by simp) (by simp)]
        simp only
        rw [hN _ (Nat.le_add_left _ _)]; rfl
  | .letDecl xs none, h => ⟨1, fun n hn r hr => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [stmtToks, Clean, List.mem_cons, not_or] at h
      obtain ⟨h0, h1⟩ := targets_clean h.2
      rw [stmtToks, h1, List.cons_append, pStmt, pNames_names xs (h1 ▸ h.2) r
        (fun ts h' => hr _ ts h' (by simp)) (fun h' => absurd h' h0)]
      split
      · rename_i heq; exact absurd (by simp) (hr _ _ (Prod.mk.inj heq).2)
      · rename_i heq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; rfl⟩
  | .letDecl xs (some e), h => by
      simp only [stmtToks, Clean, List.cons_append, List.mem_cons, List.mem_append, not_or] at h
      obtain ⟨-, hx, -, he⟩ := h
      obtain ⟨h0, h1⟩ := targets_clean hx
      obtain ⟨N, hN⟩ := pExpr_toks e he
      refine ⟨N + 1, fun n hn r hr => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [stmtToks, h1, List.cons_append, List.append_assoc]
      rw [← Nat.add_assoc, pStmt, pNames_names xs (h1 ▸ hx) _ (by simp) (by simp)]
      simp only
      rw [hN _ (Nat.le_add_left _ _) r hr.noArgs]; rfl
  | .assign xs e, h => by
      simp only [stmtToks, Clean, List.mem_cons, List.mem_append, not_or] at h
      obtain ⟨hx, -, he⟩ := h
      obtain ⟨h0, h1⟩ := targets_clean hx
      obtain ⟨x, l, h2, h3⟩ := names_head (h1 ▸ hx) h0
      obtain ⟨N, hN⟩ := pExpr_toks e he
      refine ⟨N + 1, fun n hn r hr => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h4 := pNames_names xs (h1 ▸ hx) (punct ':' :: (exprToks e ++ r)) (by simp) (by simp)
      simp only [stmtToks, h1, List.cons_append, List.append_assoc]
      rw [h2, List.cons_append] at h4 ⊢
      rw [← Nat.add_assoc, pStmt_other (.inr ⟨x, rfl, h3⟩), h4]
      simp only
      rw [hN _ (Nat.le_add_left _ _) r hr.noArgs]; rfl
  | .cond c b, h => by
      simp only [stmtToks, Clean, List.cons_append, List.mem_cons, List.mem_append, not_or] at h
      obtain ⟨-, hc, hb⟩ := h
      obtain ⟨N, hN⟩ := pExpr_toks c hc
      obtain ⟨M, hM⟩ := Reads.braces (pBlock_toks b (clean_braces.1 hb))
      refine ⟨N + M + 1, fun n hn r _ => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [stmtToks, List.cons_append, List.append_assoc]
      rw [← Nat.add_assoc, pStmt, hN _ (by omega) _ (noArgs_braces _ _), Option.bind_some,
        hM _ (by omega)]; rfl
  | .switch c cs none, h => by
      simp only [stmtToks, Clean, List.cons_append, List.mem_cons, List.mem_append, not_or] at h
      obtain ⟨-, ⟨hc, hcs⟩, -⟩ := h
      obtain ⟨N, hN⟩ := pExpr_toks c hc
      obtain ⟨M, hM⟩ := pCases_toks cs hcs none reads_none
      refine ⟨N + M + 1, fun n hn r hr => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [stmtToks, List.cons_append, List.append_assoc]
      rw [← Nat.add_assoc, pStmt, hN _ (by omega) _ (noArgs_cases _ _ hr), Option.bind_some,
        hM _ (by omega) r hr]; rfl
  | .switch c cs (some b), h => by
      simp only [stmtToks, defaultToks, Clean, List.cons_append, List.mem_cons, List.mem_append,
        not_or] at h
      obtain ⟨-, ⟨hc, hcs⟩, -, hb⟩ := h
      obtain ⟨N, hN⟩ := pExpr_toks c hc
      obtain ⟨M, hM⟩ := pCases_toks cs hcs (some b)
        (reads_some (pBlock_toks b (clean_braces.1 hb)))
      refine ⟨N + M + 1, fun n hn r hr => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [stmtToks, List.cons_append, List.append_assoc]
      rw [← Nat.add_assoc, pStmt, hN _ (by omega) _ (noArgs_cases _ _ hr), Option.bind_some,
        hM _ (by omega) r hr]; rfl
  | .forLoop i c q b, h => by
      simp only [stmtToks, Clean, List.cons_append, List.mem_cons, List.mem_append, not_or] at h
      obtain ⟨-, ⟨⟨hi, hc⟩, hq⟩, hb⟩ := h
      obtain ⟨N1, h1⟩ := Reads.braces (pBlock_toks i (clean_braces.1 hi))
      obtain ⟨N2, h2⟩ := pExpr_toks c hc
      obtain ⟨N3, h3⟩ := Reads.braces (pBlock_toks q (clean_braces.1 hq))
      obtain ⟨N4, h4⟩ := Reads.braces (pBlock_toks b (clean_braces.1 hb))
      refine ⟨N1 + N2 + N3 + N4 + 1, fun n hn r _ => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [stmtToks, List.cons_append, List.append_assoc]
      rw [← Nat.add_assoc, pStmt, h1 _ (by omega), Option.bind_some,
        h2 _ (by omega) _ (noArgs_braces _ _), Option.bind_some, h3 _ (by omega), Option.bind_some,
        h4 _ (by omega)]; rfl
  | .exprStmt e, h => by
      have he : Clean (exprToks e) := by simpa [stmtToks] using h
      obtain ⟨N, hN⟩ := pExpr_toks e he
      refine ⟨N + 1, fun n hn r hr => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨t, l, h1, h2⟩ : ∃ t l, exprToks e = t :: l ∧
          ((∃ k, t = num k) ∨ ∃ x, t = ident x ∧ keywords.contains x = false) := by
        rcases expr_head he with ⟨k, l, h1⟩ | ⟨x, l, h1, h2⟩
        · exact ⟨_, l, h1, .inl ⟨k, rfl⟩⟩
        · exact ⟨_, l, h1, .inr ⟨x, rfl, h2⟩⟩
      have h3 := pNames_expr he hr
      have h4 := hN (n + N) (Nat.le_add_left _ _) r hr.noArgs
      rw [stmtToks, h1, List.cons_append] at *
      rw [← Nat.add_assoc, pStmt_other h2]
      split
      · rename_i heq; exact absurd heq (h3 _ _)
      · rw [h4]; rfl
  | .break, _ => ⟨1, fun n hn r _ => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [stmtToks, pStmt]⟩
  | .continue, _ => ⟨1, fun n hn r _ => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [stmtToks, pStmt]⟩
  | .leave, _ => ⟨1, fun n hn r _ => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [stmtToks, pStmt]⟩
/-- a block's as the block, -/
theorem pBlock_toks : ∀ b : List (Stmt EVM.Op), Clean (tokensOf b) → Reads b
  | [], _ => ⟨1, fun n hn r => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl⟩
  | s :: ss, h => by
      rw [tokensOf, Clean, List.mem_append, not_or] at h
      obtain ⟨N, hN⟩ := pStmt_toks s h.1
      obtain ⟨M, hM⟩ := pBlock_toks ss h.2
      refine ⟨N + M + 1, fun n hn r => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨t, l, h1, h2, -⟩ := stmt_head h.1
      rw [tokensOf, List.append_assoc, ← Nat.add_assoc, pBlock]
      · rw [hN _ (by omega) _ (follows_block h.2 r), Option.bind_some, hM _ (by omega)]; rfl
      · intro ts h'; rw [h1] at h'; exact h2 (List.cons.inj h').1
/-- and the cases of a `switch` as the cases, when the default is read back. -/
theorem pCases_toks : ∀ cs : List (Literal × List (Stmt EVM.Op)), Clean (caseToks cs) →
    ∀ d, ReadsCases [] d → ReadsCases cs d
  | [], _, _, hd => hd
  | (.number k, b) :: cs, h, d, hd => by
      simp only [caseToks, exprToks, Clean, List.cons_append, List.mem_cons, List.mem_append,
        not_or, List.nil_append] at h
      obtain ⟨N, hN⟩ := Reads.braces (pBlock_toks b (clean_braces.1 h.2.2.1))
      obtain ⟨M, hM⟩ := pCases_toks cs h.2.2.2 d hd
      refine ⟨N + M + 1, fun n hn r hr => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [caseToks, exprToks, List.cons_append, List.append_assoc, List.nil_append]
      rw [← Nat.add_assoc, pCases, hN _ (by omega), Option.bind_some, hM _ (by omega) r hr]; rfl
  | (.bool _, b) :: cs, h, _, _ => absurd h (by simp [caseToks, exprToks, Clean])
  | (.string _, b) :: cs, h, _, _ => absurd h (by simp [caseToks, exprToks, Clean])
end

/-- **Different trees have different tokens.** -/
theorem tokensOf_inj {b b' : Block EVM.Op} (h : Clean (tokensOf b))
    (he : tokensOf b = tokensOf b') : b = b' := by
  obtain ⟨N, hN⟩ := pBlock_toks b h
  obtain ⟨M, hM⟩ := pBlock_toks b' (he ▸ h)
  have h1 := hN (N + M) (Nat.le_add_right _ _) []
  have h2 := hM (N + M) (Nat.le_add_left _ _) []
  rw [he, h2] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

/-! ### Tokens that come from a text -/

/-- The token of a word is not `?`. -/
theorem wordTok_clean {T : List (String × Nat)} {w : List Char} {ts : List Tok}
    (h : wordTok T w = some ts) : Clean ts := by
  unfold wordTok at h
  split at h
  · cases h; simp [Clean]
  · split at h
    · obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.1 h; simp [Clean]
    · split at h <;> cases h <;> simp [Clean]

/-- **No line of a text has the token `?`**: `lex` refuses the character. -/
theorem lex_clean {T : List (String × Nat)} (w cs : List Char) :
    ∀ {ts : List Tok}, lex T w cs = some ts → Clean ts := by
  induction w, cs using lex.induct with
  | case1 w => intro ts h; exact wordTok_clean (by simpa [lex] using h)
  | case2 w cs ih | case3 w cs ih =>
    intro ts h
    simp only [lex, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [Clean, wordTok_clean ha, ih hb]
  | case4 w c cs h1 h2 hc ih =>
    intro ts h; rw [lex, ite_eq_left hc] at h
    · exact ih h
    · exact h1
    · exact h2
  | case5 w cs h1 h2 hc ih =>
    intro ts h
    rw [lex, ite_eq_right hc, ite_eq_left rfl] at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp [Clean, wordTok_clean ha, ih hb]
    · exact h1
    · exact h2
  | case6 w c cs h1 h2 hc h3 h4 ih =>
    intro ts h
    rw [lex, ite_eq_right hc, ite_eq_right h3, ite_eq_left h4] at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      have : c ≠ '?' := by rintro rfl; simp at h4
      simp [Clean, wordTok_clean ha, ih hb, this.symm]
    · exact h1
    · exact h2
  | case7 w c cs h1 h2 hc h3 h4 =>
    intro ts h
    rw [lex, ite_eq_right hc, ite_eq_right h3, ite_eq_right h4] at h
    · cases h
    · exact h1
    · exact h2

/-- Nor has an assembly block. -/
theorem readBody_clean {T : List (String × Nat)} : ∀ (ls : List (List Char)) (d : Nat)
    {ts : List Tok} {rest : List (List Char)}, readBody T d ls = some (ts, rest) → Clean ts
  | [], _, _, _, h => by cases h
  | l :: ls, d, ts, rest, h => by
      rw [readBody] at h
      split at h
      · cases h; simp [Clean]
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨a, ha, d', -, ⟨b, r⟩, hb, rfl, rfl⟩ := h
        simp [Clean, lex_clean _ _ ha, readBody_clean ls d' hb]

/-- **An assembly block that the reader accepts is the text of at most one tree.** -/
theorem tree_unique {T : List (String × Nat)} {d : Nat} {ls rest : List (List Char)}
    {ts : List Tok} (h : readBody T d ls = some (ts, rest)) {b b' : Block EVM.Op}
    (hb : tokensOf b = ts) (hb' : tokensOf b' = ts) : b = b' :=
  tokensOf_inj (hb ▸ readBody_clean _ _ h) (hb.trans hb'.symm)

/-- Nor have the two assembly blocks of a verifier. -/
theorem readVerifier_clean {text : String} {fr : Frame} (h : readVerifier text = some fr) :
    Clean fr.head ∧ Clean fr.main := by
  simp only [readVerifier, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, _, -, _, -, _, -, _, _, hhead, _, -, _, _, hmain, h⟩ := h
  obtain ⟨_, -, h⟩ := h
  split at h
  · cases h; exact ⟨readBody_clean _ _ hhead, readBody_clean _ _ hmain⟩
  · cases h

/-- **The trees of a generated verifier are the only ones that its text can be read as.** In words:
    whatever `Midfall.gen` returns, the trusted reader finds two assembly blocks in the text of its
    verifier; the first has the tokens of `A.headGuard` and of no other tree, the second those of
    `A.main` and of no other. No hypothesis beyond success. -/
theorem gen_onlyTrees {H : Halo2.Hash} {I : GenInput} {A : Artifacts} (h : gen H I = .ok A) :
    ∃ fr, readVerifier A.verifierSol = some fr ∧
      (∀ b, tokensOf b = fr.head ↔ b = A.headGuard) ∧ (∀ b, tokensOf b = fr.main ↔ b = A.main) := by
  obtain ⟨⟨fr, h1, h2, h3⟩, -⟩ := gen_printedText H I A h
  obtain ⟨c1, c2⟩ := readVerifier_clean h1
  refine ⟨fr, h1, fun b => ⟨fun hb => ?_, fun hb => hb ▸ h2.symm⟩,
    fun b => ⟨fun hb => ?_, fun hb => hb ▸ h3.symm⟩⟩
  · exact tokensOf_inj (hb ▸ c1) (hb.trans h2)
  · exact tokensOf_inj (hb ▸ c2) (hb.trans h3)

end Midfall.Proofs.Text.Unique
