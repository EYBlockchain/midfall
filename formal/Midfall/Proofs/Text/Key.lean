import Midfall.Proofs.Text.Verifier
import Midfall.Gen.KeyContract

/-!
# Midfall.Proofs.Text.Key: the text of the key contract deploys the payload

## Purpose
The second half of the statement `PrintedText`, for the printing functions: if the lines
`keyLines P` pass the generator's test `printable`, the reader of `Midfall.Spec.Text` finds in their
text the bytes of `KeyPlan.runtime` after the first. Layer 6 (`Proofs`) of SPEC §5.3.

## Main definitions
* `storeWord`: the statement that stores a word of the payload.

## Main statements
* `toAstL_keyCode`: the printed constructor is the one the reader expects.
* `readKey_key`: the reader finds the payload in the text.

## Proof strategy
The sections of the constructor are put together into one list of statements, word `i` at offset
`32 * i` (`toAstL_labels`, `toAstL_commsC`, `List.range_add`). The words are found again in the
tokens by induction on the list (`storedWords_constructor`). The text around the constructor is
read as in `Midfall.Proofs.Text.Verifier`.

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

/-! ### The words of the constructor -/

/-- The statement that stores word `i` of the payload `ws`. -/
def storeWord (ws : List Nat) (i : Nat) : Stmt EVM.Op :=
  .exprStmt (.builtin .mstore [.builtin .add [.var "payload", .lit (.number (32 * i))],
    .lit (.number (ws.getD i 0))])

/-- Comment lines are no statement. -/
theorem toAstL_comments (ls : List String) :
    toAstL (ls.map fun s => .trivia (.comment s)) = [] := by
  have := toAstL_trivia (ls.map .comment); rwa [List.map_map] at this

/-- The tree of one word is the statement that stores it. -/
theorem toAstL_wordC (P : KeyPlan) (i : Nat) (l : String) :
    toAstL [P.wordC i l] = [storeWord P.words.toList i] := by
  simp [KeyPlan.wordC, toAstL, Cst.toAst, CExpr.toExpr, toExprL, padded, storeWord]

/-- The words of a section with labels: one statement for each. -/
theorem toAstL_labels (P : KeyPlan) (ls : List String) (k : Nat) :
    toAstL (ls.mapIdx fun i => P.wordC (k + i)) =
      (List.range ls.length).map fun i => storeWord P.words.toList (k + i) := by
  induction ls generalizing k with
  | nil => rfl
  | cons l ls ih =>
      rw [List.mapIdx_cons, ← List.singleton_append, toAstL_append, toAstL_wordC, List.length_cons,
        List.range_succ_eq_map, List.map_cons, List.map_map]
      have := ih (k + 1)
      simp only [Nat.add_assoc, Nat.add_comm 1] at this
      rw [this]; rfl

/-- The words of a section of commitments, four for each. -/
theorem toAstL_commsC (P : KeyPlan) (first count : Nat) (vec : String)
    (comment : Nat → List String) : toAstL (P.commsC first count vec comment) =
      (List.range (4 * count)).map fun i => storeWord P.words.toList (first + i) := by
  induction count with
  | zero => rfl
  | succ n ih =>
      have := toAstL_labels P (g1Parts.map fun part => s!"{vec}[{n}].{part}") (first + 4 * n)
      rw [KeyPlan.commsC, List.range_succ, List.flatMap_append, toAstL_append, ← KeyPlan.commsC, ih,
        List.flatMap_singleton, toAstL_append, toAstL_comments, List.nil_append,
        Nat.mul_succ, List.range_add,
        List.map_append, List.map_map]
      congr 1

/-- Words with comments before them: the comments say nothing. -/
theorem toAstL_labelCs (P : KeyPlan) (ls : List (List String × String)) : ∀ start,
    toAstL (ls.mapIdx fun i => P.labelC (start + i)).flatten =
      (List.range ls.length).map fun i => storeWord P.words.toList (start + i) := by
  induction ls with
  | nil => exact fun _ => rfl
  | cons l ls ih =>
      intro start
      have h1 : ∀ i, toAstL (P.labelC i l) = [storeWord P.words.toList i] := fun i => by
        rw [KeyPlan.labelC, toAstL_append, toAstL_comments, List.nil_append]
        exact toAstL_labels P [l.2] i
      have h2 : (fun i => P.labelC (start + (i + 1))) = fun i => P.labelC (start + 1 + i) := by
        funext i; rw [Nat.add_assoc, Nat.add_comm 1 i]
      rw [List.mapIdx_cons, List.flatten_cons, toAstL_append, h1, h2, ih (start + 1),
        List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, List.singleton_append, List.cons.injEq, true_and]
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 i]

/-- **The tree of the key's constructor is the constructor the reader expects**, for the words of
    the key. `hs`: the sections fill the payload (`KeyPlan.of`). -/
theorem toAstL_keyCode {P : KeyPlan} (hs : P.size = P.words.size) :
    toAstL (keyCode P) = keyConstructor P.words.toList := by
  have hl : P.labels.length = vkHeaderWords + P.quotientConsts + P.quotientProgram := by
    simp only [KeyPlan.labels, List.length_append, List.length_replicate, List.length_map,
      List.length_range]
    rfl
  have h1 := toAstL_labelCs P P.labels 0
  simp only [Nat.zero_add, hl] at h1
  have hm : P.words.toList.mapIdx (fun i w => (.exprStmt (.builtin .mstore
      [.builtin .add [.var "payload", .lit (.number (32 * i))], .lit (.number w)]) : Stmt EVM.Op)) =
      (List.range P.words.toList.length).map (storeWord P.words.toList) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_mapIdx] at hi
    simp [storeWord, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [keyConstructor, hm, Array.length_toList, ← hs]
  simp only [keyCode, toAstL_append, toAstL_comments, h1, toAstL_commsC, KeyPlan.size,
    List.nil_append,
    List.range_add, List.map_append, List.map_map]
  simp only [List.append_assoc, List.nil_append]
  rfl

/-- The words are found in the constructor's tokens. -/
theorem storedWords_constructor (ws : List Nat) :
    storedWords (tokensOf (keyConstructor ws)) = ws := by
  have key : ∀ (ws : List Nat) (k n : Nat), storedWords (tokensOf (ws.mapIdx (fun i w =>
      .exprStmt (.builtin .mstore [.builtin .add [.var "payload", .lit (.number (32 * (k + i)))],
        .lit (.number w)])) ++ [.exprStmt (.builtin .ret [.var "runtime", .lit (.number n)])])) =
      ws := by
    intro ws
    induction ws with
    | nil => intro k n; rfl
    | cons w ws ih =>
        intro k n
        have := ih (k + 1) n
        simp only [Nat.add_assoc, Nat.add_comm 1] at this
        rw [List.mapIdx_cons, List.cons_append, tokensOf]
        change w :: storedWords (tokensOf _) = _
        rw [this]
  have := key ws 0 (1 + 32 * ws.length)
  simp only [Nat.zero_add] at this
  rw [keyConstructor, List.append_assoc, tokensOf_append]
  -- the first word after the three statements before is `mstore` or `return`
  cases ws with
  | nil => rfl
  | cons w ws => rw [List.mapIdx_cons, List.cons_append] at this ⊢; exact this

/-- **The text of the key contract deploys the key's payload.** -/
theorem readKey_key {P : KeyPlan} (h : printable (keyLines P) = true)
    (hs : P.size = P.words.size) (hw : ∀ w ∈ P.words.toList, w < 2 ^ 256) :
    readKey (solText (keyLines P)) = some P.runtime.tail := by
  obtain ⟨hT, hok, -⟩ := ok_of_printable h
  have hcode : codeLines (solText (keyLines P)) = code (keyLines P) :=
    codeLines_solText (one_line hT hok) (by simp [keyLines, solLines, fixedL, SolLine.lines])
  have ht : constTable (keyLines P) = [] := by
    simp only [keyLines, keyBanner, constTable_append, constTable_docL, constTable_fixedL]; rfl
  rw [readTable, ht] at hT hok
  have hi : ∀ body, asmBlock false body =
    fixedL ["        assembly {"] ++ [.asm 12 body] ++ fixedL ["        }"] := fun _ => rfl
  have h1 : code (fixedL
      ["// SPDX-License-Identifier: CC0-1.0", "", "pragma solidity ^0.8.24;", ""]) =
    ["pragma solidity ^0.8.24;".toList] := by rfl
  have hn := hok (.header P.name) (by simp [keyLines, keyBanner])
  have hb := readBody_asm hT (hok (.asm 12 (keyCode P)) (by simp [keyLines, asmBlock])) 12
  have hL : code (keyLines P) = "pragma solidity ^0.8.24;".toList ::
      ("contract " ++ P.name ++ " {").toList ::
      (["    constructor() {", "        assembly {"].map String.toList ++
      (code [.asm 12 (keyCode P)] ++ "        }".toList :: ["    }", "}"].map String.toList)) := by
    simp only [keyLines, keyBanner, hi, Ok_append] at hok ⊢
    simp only [code_append, h1, code_header hn, code_docL (T := asmTable []), hok,
      List.append_assoc]
    simp (disch := decide +kernel) only [code_fixedL, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
  rw [toAstL_keyCode hs] at hb
  have hw' : (P.words.toList.all fun w => decide (w < 2 ^ 256)) = true := by
    rw [List.all_eq_true]; exact fun w h => by simpa using hw w h
  simp only [readKey, hcode, hL, expectHeader_eq hn, Option.bind_eq_bind, Option.bind_some,
    expect_append, hb, expect_self, storedWords_constructor, hw', guard]
  rfl

end Midfall.Proofs.Text
