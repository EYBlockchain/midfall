import Midfall.Gen.ToCst
import Midfall.Proofs.Lowering.Block

/-!
# Midfall.Proofs.Text.Link: the printed tree erases to the code's Yul

## Purpose
A builder writes one decorated value (`Midfall.Ir.PCode`). It is printed through
`PCode.toCst` (the tree, `Midfall.Gen.ToCst`) and proved about through `PCode.toACode` (the code,
`Midfall.Ir.PCode`). This file proves, once for every value, that the two meet: the tree's
erasure `toAstL` is the code's erasure `emitL`. So the Yul the soundness theorems speak of is the
Yul of the text that is printed, up to the parser (SPEC §9, "Text to tree"). Layer 6 of
SPEC §5.3 (a proof; it imports the generator's `toCst` and the lowering's main-block lemmas).

## Main definitions
None.

## Main statements
* `toAstL_toCstL`: for a statement list, the erasure of its tree is the erasure of its code.
* `PFn.toAst_toCst`: a helper definition's tree erases to one `function` whose body is the
  erasure of the helper's code.
* `isBlockOf_of_trees`: code, then helper definitions, then code, printed as trees, is a main
  block for the helpers' table and the code (the shape the soundness theorem for a main block
  takes, `IsBlockOf`, SPEC §12.1).

## Proof strategy
`toAst_toCst` and `toAstL_toCstL` by mutual structural recursion on the code, one case per
constructor: each case unfolds both erasures, and the expression cases reduce to
`toExpr_toCExpr` (an expression's tree erases to its code's Yul), proved by induction on the
expression. Trivia items erase to nothing (`toAstL_trivia`), a trailing comment changes no
statement (`toAstL_postLast`), and erasure distributes over `++` (`toAstL_append`).
`isBlockOf_of_trees` rewrites the tree's erasure into the definitions' and the code's erasures
and concludes with `isBlockOf_append` and `isBlockOf_concat`.

## Assumptions
None.

## References
SPEC §9 ("Text"), §12.1 (the main block), §5.3; PLAN §3 decision 42.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Text
open YulSemantics YulSemantics.EVM Midfall.Ir Midfall.Gen Midfall.Proofs.Lowering

/-- Erasure of trees distributes over `++`. Used throughout this file. -/
theorem toAstL_append (p q : List Cst) : toAstL (p ++ q) = toAstL p ++ toAstL q := by
  induction p with
  | nil => rfl
  | cons c p ih => simp only [List.cons_append, toAstL, ih, List.append_assoc]

/-- Trivia items erase to no statement. Used for `pre` and for a helper's leading trivia. -/
theorem toAstL_trivia (t : List Trivia) : toAstL (t.map Cst.trivia) = [] := by
  induction t with
  | nil => rfl
  | cons x t ih => simp only [List.map_cons, toAstL, Cst.toAst, ih, List.nil_append]

/-- A trailing comment changes no statement. Used for `post`. -/
theorem toAstL_postLast (g : Nat) (s : String) (l : List Cst) :
    toAstL (postLast g s l) = toAstL l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
      cases l with
      | nil => simp [postLast, toAstL, Cst.toAst]
      | cons d l => simp only [postLast] at ih ⊢; simp only [toAstL, ih]

/-- Putting a call's arguments on their own lines changes no erasure. Used for `brkRhs`. -/
theorem toAstL_brkFirst (l : List Cst) : toAstL (brkFirst l) = toAstL l := by
  unfold brkFirst
  split <;> simp [toAstL, Cst.toAst, CExpr.toExpr]

/-- Printing items at one indentation changes no erasure. Used for `flush`. -/
theorem toAstL_flush (l : List Cst) : toAstL (l.map .flush) = toAstL l := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [List.map_cons, toAstL, Cst.toAst, ih]

/-- An expression's tree erases to its code's Yul. Used by every case of `toAst_toCst`. -/
theorem toExpr_toCExpr (e : PExpr) : e.toCExpr.toExpr = e.toAExpr.toYul := by
  induction e with
  | lit | var | cdsize => rfl
  | brk e ih | pad _ e ih | note _ e ih =>
      simpa only [PExpr.toCExpr, PExpr.toAExpr, CExpr.toExpr] using ih
  | rom o a _ ih =>
      cases o <;> simp [PExpr.toCExpr, PExpr.toAExpr, RomOp.wrapC, RomOp.wrap, CExpr.toExpr,
        toExprL, AExpr.toYul, ih]
  | load a _ _ ih | cd a ih | op1 _ a ih | ext _ a ih =>
      simp [PExpr.toCExpr, PExpr.toAExpr, CExpr.toExpr, toExprL, AExpr.toYul, ih]
  | op2 _ a b iha ihb | keccak a b _ _ _ iha ihb =>
      simp [PExpr.toCExpr, PExpr.toAExpr, CExpr.toExpr, toExprL, AExpr.toYul, iha, ihb]
  | op3 _ a b n iha ihb ihn =>
      simp [PExpr.toCExpr, PExpr.toAExpr, CExpr.toExpr, toExprL, AExpr.toYul, iha, ihb, ihn]

/-- The same with a call in the place of a variable. Used for `withCall`. -/
theorem toExpr_toCExprAt (h : String) (c : CExpr) (e : PExpr) :
    (e.toCExprAt h c).toExpr = e.toAExpr.toYulAt h c.toExpr := by
  induction e with
  | lit | cdsize => rfl
  | var x => simp only [PExpr.toCExprAt, PExpr.toAExpr, AExpr.toYulAt]; split <;> rfl
  | brk e ih | pad _ e ih | note _ e ih =>
      simpa only [PExpr.toCExprAt, PExpr.toAExpr, CExpr.toExpr] using ih
  | rom o a _ ih =>
      cases o <;> simp [PExpr.toCExprAt, PExpr.toAExpr, RomOp.wrapC, RomOp.wrap, CExpr.toExpr,
        toExprL, AExpr.toYulAt, ih]
  | load a _ _ ih | cd a ih | op1 _ a ih | ext _ a ih =>
      simp [PExpr.toCExprAt, PExpr.toAExpr, CExpr.toExpr, toExprL, AExpr.toYulAt, ih]
  | op2 _ a b iha ihb | keccak a b _ _ _ iha ihb =>
      simp [PExpr.toCExprAt, PExpr.toAExpr, CExpr.toExpr, toExprL, AExpr.toYulAt, iha, ihb]
  | op3 _ a b n iha ihb ihn =>
      simp [PExpr.toCExprAt, PExpr.toAExpr, CExpr.toExpr, toExprL, AExpr.toYulAt, iha, ihb, ihn]

/-- A call's argument trees erase to its arguments' Yul. Used for helper calls. -/
theorem toExprL_map (as : List PExpr) :
    toExprL (as.map PExpr.toCExpr) = (as.map PExpr.toAExpr).map AExpr.toYul := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [toExprL, toExpr_toCExpr, ih]

/-- The input-length tree erases to the call's printed length. Used by `scC_toExpr`. -/
theorem inC_toExpr (io : PCallIO) : io.inC.toExpr = io.toCallIO.lenE.toYul := by
  cases h : io.inL <;>
    simp [PCallIO.inC, PCallIO.toCallIO, CallIO.lenE, h, CExpr.toExpr, toExpr_toCExpr,
      AExpr.toYul]

/-- The `staticcall` tree erases to the call's printed `staticcall`. Used for precompile calls. -/
theorem scC_toExpr (io : PCallIO) : io.scC.toExpr = io.toCallIO.scYul := by
  simp [PCallIO.scC, CallIO.scYul, CExpr.toExpr, toExprL, toExpr_toCExpr, inC_toExpr]
  simp [PCallIO.toCallIO]

/-- The output-length tree erases to the call's printed length test. Used for precompile
    calls. -/
theorem lenC_toExpr (io : PCallIO) : io.lenC.toExpr = io.toCallIO.lenYul := by
  simp [PCallIO.lenC, PCallIO.toCallIO, CallIO.lenYul, CExpr.toExpr, toExprL]

/-- `toCstL` of a cons, as an equation for `rw`. Used by `toAstL_toCstL`. -/
theorem toCstL_cons (c : PCode) (cs : List PCode) : toCstL (c :: cs) = c.toCst ++ toCstL cs :=
  rfl

mutual
/-- **The link, one statement**: the erasure of `c`'s tree is the erasure of `c`'s code. The step of
    `toAstL_toCstL`; one case per constructor (see the module's proof strategy). -/
theorem toAst_toCst : ∀ (c : PCode), toAstL c.toCst = c.toACode.emit
  | .letE x e => by
      simp [PCode.toCst, toAstL, Cst.toAst, PCode.toACode, ACode.emit, toExpr_toCExpr]
  | .let0 x => rfl
  | .assign x e => by
      simp [PCode.toCst, toAstL, Cst.toAst, PCode.toACode, ACode.emit, toExpr_toCExpr]
  | .store a r i e => by
      simp [PCode.toCst, toAstL, Cst.toAst, PCode.toACode, ACode.emit, toExpr_toCExpr,
        CExpr.toExpr, toExprL]
  | .copyCd d r i s w f => by
      simp [PCode.toCst, toAstL, Cst.toAst, PCode.toACode, ACode.emit, toExpr_toCExpr,
        CExpr.toExpr, toExprL]
  | .copyM d r i s r' i' w f => by
      simp [PCode.toCst, toAstL, Cst.toAst, PCode.toACode, ACode.emit, toExpr_toCExpr,
        CExpr.toExpr, toExprL]
  | .revert0 => rfl
  | .block b => by
      simp only [PCode.toCst, toAstL, Cst.toAst, PCode.toACode, ACode.emit, List.append_nil]
      rw [toAstL_toCstL b]
  | .ifNZ c b fl => by
      simp only [PCode.toCst, toAstL, Cst.toAst, PCode.toACode, ACode.emit, List.append_nil,
        toExpr_toCExpr]
      rw [toAstL_toCstL b]
  | .forN n i c p b lay => by
      simp only [PCode.toCst, toAstL, Cst.toAst, PCode.toACode, ACode.emit, List.append_nil,
        toExpr_toCExpr]
      rw [toAstL_toCstL i, toAstL_toCstL (p 0), toAstL_toCstL (b 0)]
  | .call d rs f as inst => by
      cases d <;> by_cases hr : rs = [] <;>
        simp [PCode.toCst, toAstL, Cst.toAst, PCode.toACode, ACode.emit, CExpr.toExpr,
          toExprL_map, hr]
  | .withCall d x h e f as inst => by
      cases d <;>
        simp [PCode.toCst, toAstL, Cst.toAst, PCode.toACode, ACode.emit, CExpr.toExpr,
          toExprL_map, toExpr_toCExprAt]
  | .leave => rfl
  | .callRevert s io => by
      simp [PCode.toCst, toAstL, Cst.toAst, PCode.toACode, ACode.emit, CExpr.toExpr, toExprL,
        scC_toExpr, lenC_toExpr, revertC, revertYul]
  | .callFlag s x io => by
      simp [PCode.toCst, toAstL, Cst.toAst, PCode.toACode, ACode.emit, CExpr.toExpr, toExprL,
        scC_toExpr, lenC_toExpr]
  | .ret a r i => by
      simp [PCode.toCst, toAstL, Cst.toAst, PCode.toACode, ACode.emit, CExpr.toExpr, toExprL,
        toExpr_toCExpr]
  | .switch e n key arm fmt => by
      simp only [PCode.toCst, toAstL, Cst.toAst, PCode.toACode, ACode.emit, List.append_nil,
        toExpr_toCExpr]
      have h := fun j => toAstL_toCstL (arm j)
      simp only [h]
  | .codeCopy a d w f => by
      simp [PCode.toCst, toAstL, Cst.toAst, PCode.toACode, ACode.emit, CExpr.toExpr, toExprL,
        toExpr_toCExpr]
  | .pop e => by
      simp [PCode.toCst, toAstL, Cst.toAst, PCode.toACode, ACode.emit, CExpr.toExpr, toExprL,
        toExpr_toCExpr]
  | .brkRhs c => by
      simp only [PCode.toCst, PCode.toACode, toAstL_brkFirst]
      exact toAst_toCst c
  | .flush c => by
      simp only [PCode.toCst, PCode.toACode, toAstL_flush]
      exact toAst_toCst c
  | .after c t => by
      simp only [PCode.toCst, PCode.toACode, toAstL_append, toAstL_trivia, List.append_nil]
      exact toAst_toCst c
  | .pre t c => by
      simp only [PCode.toCst, PCode.toACode, toAstL_append, toAstL_trivia, List.nil_append]
      exact toAst_toCst c
  | .post g s c => by
      simp only [PCode.toCst, PCode.toACode, toAstL_postLast]
      exact toAst_toCst c
/-- **The link: the printed tree erases to the code's Yul.** Reading guide:
    * Statement: for every decorated statement list `pcs`, the Yul the tree `toCstL pcs` erases to
      (`toAstL`, which drops comments, blank lines, number formats and layouts) is the Yul the
      code `toACodeL pcs` erases to (`emitL`, the Yul every soundness theorem is about).
    * Hypotheses: none.
    * Not said: anything about the text. That the printed text (`Midfall.Gen.printL`) parses
      to `toAstL` of the tree is solc's parser, trusted (SPEC §9, "Text to tree"), and byte
      identity with the Rust output is a test (`test/text`). Nor does it say that a loop's
      iterations other than 0 erase alike (only iteration 0 is printed): the check asks that
      separately (`ACode.check`, case `forN`).
    * Used by `PFn.toAst_toCst` and `isBlockOf_of_trees`; meant for the generator's main
      theorem (PLAN §5.2, not yet written), to turn the printed main block into the code's
      erasure. -/
theorem toAstL_toCstL : ∀ (pcs : List PCode),
    toAstL (toCstL pcs) = emitL (toACodeL pcs)
  | [] => rfl
  | c :: cs => by
      rw [toCstL_cons, toAstL_append, toAst_toCst c, toAstL_toCstL cs]
      rfl
end

/-- **The link for a helper definition.** Reading guide:
    * Statement: the tree of the helper definition `f` (its leading trivia, then one
      `function`) erases to exactly one Yul `function` with `f`'s name, parameters and
      results, whose body is the erasure `emitL` of `f`'s code.
    * Not said: anything about the helper's call instances; that each instance erases to the
      printed body is a separate fact per helper (the `rfl` theorems of `Midfall.Ir.Helpers`
      give the instance as the erased body).
    * Used by `isBlockOf_of_trees`. -/
theorem PFn.toAst_toCst (f : PFn) :
    toAstL f.toCst = [.funDef f.name f.params f.rets (emitL (toACodeL f.body))] := by
  simp only [PFn.toCst, toAstL_append, toAstL_trivia, List.nil_append, toAstL, Cst.toAst,
    List.append_nil]
  rw [toAstL_toCstL f.body]

/-- **A main block from trees.** Reading guide:
    * Statement: print code `p₁`, then the helper definitions `fs`, then code `p₂`, as one list
      of trees. Its erasure is a main block (`IsBlockOf`, SPEC §12.1) for the helper table
      `fs.map PFn.sig` (each helper's printed body being its erased code) and the code
      `toACodeL p₁ ++ toACodeL p₂`. This is the generator's shape: the quotient helpers sit in
      the middle of the main block
      (`templates/partials/verifier/QuotientAndLinearization.yul:47-49`).
    * Not said: that the code's helper-call instances erase to the table's bodies (the check
      asks that at each call, `ACode.check`, case `call`), nor anything about the helpers'
      names (`IsBlockOf` asks nothing of them).
    * Used by nothing yet; meant for the generator's main theorem (PLAN §5.2, not yet written),
      to apply the soundness theorem for a main block to the printed contract. -/
theorem isBlockOf_of_trees (p₁ p₂ : List PCode) (fs : List PFn) :
    IsBlockOf (fs.map PFn.sig) (toACodeL p₁ ++ toACodeL p₂)
      (toAstL (toCstL p₁ ++ fs.flatMap PFn.toCst ++ toCstL p₂)) := by
  -- 1. The definitions' trees erase to the table's printed definitions, by induction on `fs`.
  have hfs : toAstL (fs.flatMap PFn.toCst) = emitFns (fs.map PFn.sig) := by
    induction fs with
    | nil => rfl
    | cons f fs ih =>
        simp only [List.flatMap_cons, toAstL_append, PFn.toAst_toCst f, ih]
        rfl
  -- 2. Rewrite the whole erasure as code, definitions, code.
  rw [toAstL_append, toAstL_append, toAstL_toCstL p₁, toAstL_toCstL p₂, hfs]
  -- 3. `p₁` alone (no definitions) and the definitions before `p₂` are main blocks; concatenate.
  have e1 := isBlockOf_append ([] : Fns) (toACodeL p₁)
  have e2 := isBlockOf_append (fs.map PFn.sig) (toACodeL p₂)
  have := isBlockOf_concat e1 e2
  simpa [emitFns] using this

end Midfall.Proofs.Text
