import Midfall.Ir.Helpers
import Midfall.Proofs.Coverage.Ext

/-!
# Midfall.Proofs.Coverage.Helpers: facts about the helper-table entries

## Purpose
The check accepts a helper call only if the call's annotated instance erases to the body in the
helper table (`stmtsBeq`). That fact is about emitted Yul, and it is the same for every call site
of a helper; it is proved here once per helper, so that no block file states anything about
emitted Yul (PLAN §3, decision 46). The smallest helper tables the block triples are proved in
are named here too. Layer: coverage (SPEC §3, §11).

## Main definitions
* `g1C L`, `sqC L tm`, `siC L`: the context with the layout `L` and the one helper a block calls
  (`common_uncompressed_g1`, `squeeze_to`, `scalar_inv`).

## Main statements
* `stmtsBeq_refl`: the comparison says yes on two equal pieces of Yul.
* `g1I_erase`, `sq_erase`, `si_erase`: every call instance of the helper erases to the body in
  its table entry (`Midfall.Ir.g1Sig`, `sqSig`, `siSig`).

## Proof strategy
The erasure of an instance does not depend on its annotations, so both sides of each comparison are
the same Yul (`rfl`), whatever the addresses printed in it. `stmtsBeq_refl`, by induction on the
syntax, says that the comparison of a piece of Yul with itself is `true`.

## Assumptions
None.

## References
SPEC §12.1 ("Helpers"); PLAN §3 decisions 44 and 46. The helpers are those of
`Midfall.Ir.Helpers` (deployed contract lines 313–425).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir
open YulSemantics.SyntaxEq

/-- The context of the advice loop: the layout `L`, `common_uncompressed_g1` alone. -/
def g1C (L : Layout) : Ctx := ⟨L, [g1Sig]⟩

/-- The context of the squeeze call site: the layout `L`, `squeeze_to` alone. -/
def sqC (L : Layout) (tm : Nat) : Ctx := ⟨L, [sqSig tm]⟩

/-- The context of the `scalar_inv` call site: the layout `L`, `scalar_inv` alone. -/
def siC (L : Layout) (A : Nat := 0x2600) : Ctx := ⟨L, [siSig A]⟩

/-! ### Instances erase to their table entry

The check compares two pieces of Yul with the vendored test `stmtsBeq`. For the same piece twice it
says yes, whatever parameters the piece has. -/

section
set_option linter.unusedSectionVars false
variable {Op : Type} [BEq Op] [LawfulBEq Op]

mutual
/-- `exprBeq` says yes on equal expressions. -/
theorem exprBeq_refl : ∀ e : Expr Op, exprBeq e e = true
  | .lit _ | .var _ => by simp [exprBeq]
  | .builtin _ as | .call _ as => by simp [exprBeq, exprsBeq_refl as]
/-- `exprsBeq` says yes on equal lists. -/
theorem exprsBeq_refl : ∀ es : List (Expr Op), exprsBeq es es = true
  | [] => rfl
  | e :: es => by simp [exprsBeq, exprBeq_refl e, exprsBeq_refl es]
end

mutual
/-- `stmtBeq` says yes on equal statements. -/
theorem stmtBeq_refl : ∀ s : Stmt Op, stmtBeq s s = true
  | .block b | .funDef _ _ _ b => by simp [stmtBeq, stmtsBeq_refl b]
  | .letDecl _ none => by simp [stmtBeq, optionalExprBeq]
  | .letDecl _ (some e) | .assign _ e | .exprStmt e => by
      simp [stmtBeq, optionalExprBeq, exprBeq_refl e]
  | .cond c b => by simp [stmtBeq, exprBeq_refl c, stmtsBeq_refl b]
  | .switch c cs none => by
      simp [stmtBeq, optionalStmtsBeq, exprBeq_refl c, casesBeq_refl cs]
  | .switch c cs (some d) => by
      simp [stmtBeq, optionalStmtsBeq, exprBeq_refl c, casesBeq_refl cs, stmtsBeq_refl d]
  | .forLoop i c p b => by
      simp [stmtBeq, exprBeq_refl c, stmtsBeq_refl i, stmtsBeq_refl p, stmtsBeq_refl b]
  | .break | .continue | .leave => by simp [stmtBeq]
/-- **The comparison of two pieces of Yul says yes when they are the same.** -/
theorem stmtsBeq_refl : ∀ ss : List (Stmt Op), stmtsBeq ss ss = true
  | [] => by simp [stmtsBeq]
  | s :: ss => by simp [stmtsBeq, stmtBeq_refl s, stmtsBeq_refl ss]
/-- `casesBeq` says yes on equal lists. -/
theorem casesBeq_refl : ∀ cs : List (Literal × Block Op), casesBeq cs cs = true
  | [] => by simp [casesBeq]
  | (_, b) :: cs => by simp [casesBeq, stmtsBeq_refl b, casesBeq_refl cs]
end
end

/-- Every annotated instance of `common_uncompressed_g1` erases to its table entry's body. -/
theorem g1I_erase (i : Nat) : stmtsBeq (emitL (g1I i)) g1Sig.2.body = true := stmtsBeq_refl _

/-- Every annotated instance of `scalar_inv` erases to its table entry's body. -/
theorem si_erase (s A : Nat) : stmtsBeq (emitL (siI s A)) (siSig A).2.body = true :=
  stmtsBeq_refl _

/-- Every annotated instance of `squeeze_to` erases to its table entry's body. -/
theorem sq_erase (tm w ic : Nat) :
    stmtsBeq (emitL (squeezeI tm w "ch" ic)) (sqSig tm).2.body = true := stmtsBeq_refl _

end Midfall.Proofs.Coverage
