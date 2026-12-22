import Midfall.Gen.Main
import Midfall.Proofs.Text.Link
import Midfall.Proofs.Lowering.Block

/-!
# Midfall.Proofs.Text.Main: the assembled block is its helpers and its code

## Purpose
`Midfall.Gen.Main` builds three things from one list of parts: the printed tree, the code the check
runs on, and the helper table. This file proves that they belong together: the tree, without its
decorations, is a main block for that table and that code (`Midfall.Ir.IsBlockOf`). It is the field
`block` of `Midfall.Proofs.Lowering.MainChecked`, for every plan at once. Layer: text (SPEC §9).

## Main statements
* `isBlockOf_parts`: the statement, for any list of parts.

## Proof strategy
Each part is a main block for its own table and code: blank lines erase to nothing, helpers to their
definitions, code to its erasure (`toAstL_toCstL`). Main blocks concatenate (`isBlockOf_concat`);
induction on the list.

## Assumptions
None.

## References
PLAN §3 decision 40; SPEC §12.1.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Text
open Midfall.Ir Midfall.Gen Midfall.Proofs.Lowering

/-- The helpers' trees erase to the table's definitions. -/
theorem toAstL_fns (fs : List PFn) :
    toAstL (fs.flatMap PFn.toCst) = emitFns (fs.map PFn.sig) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      rw [List.flatMap_cons, toAstL_append, PFn.toAst_toCst, ih]
      rfl

/-- One part is a main block for its own table and code. -/
theorem isBlockOf_part (p : MainPart) : IsBlockOf p.table p.acode (toAstL p.cst) := by
  have hf (F : Fns) : IsBlockOf F [] (emitFns F) := by
    simpa [emitL] using isBlockOf_append F []
  cases p with
  | gap t =>
      simpa [MainPart.cst, MainPart.table, MainPart.acode, toAstL_trivia, emitFns] using hf []
  | code c =>
      simpa [MainPart.cst, MainPart.table, MainPart.acode, toAstL_toCstL, emitFns] using
        isBlockOf_append [] (toACodeL c)
  | fns t fs g =>
      cases g <;>
        simpa [MainPart.cst, MainPart.table, MainPart.acode, toAstL_postLast, toAstL_append,
          toAstL_trivia, toAstL_fns] using hf (fs.map PFn.sig)

/-- **The assembled block.** Reading guide:
    * Statement: for every list of parts, the printed tree without its decorations consists of the
      definitions of the helper table, in order, and the erasure of the code, in order.
    * It does not say: that the check accepts the code, nor that the text is Rust's.
    * Used by: the generator's proof, for the field `block` of `MainChecked`. -/
theorem isBlockOf_parts (ps : List MainPart) :
    IsBlockOf (partsFns ps) (partsCode ps) (toAstL (partsCst ps)) := by
  induction ps with
  | nil =>
      simpa [partsFns, partsCode, partsCst, emitFns, emitL, toAstL] using isBlockOf_append [] []
  | cons p ps ih =>
      have h := isBlockOf_concat (isBlockOf_part p) ih
      rwa [← toAstL_append] at h

end Midfall.Proofs.Text
