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
* `sqYul tm`: `squeeze_to`'s printed body, transcribed (its address `tm` is symbolic, so the
  comparison is not closed by evaluation).

## Main statements
* `g1I_erase`, `sq_erase`, `si_erase`: every call instance of the helper erases to the body in
  its table entry (`Midfall.Ir.g1Sig`, `sqSig`, `siSig`).

## Proof strategy
For `common_uncompressed_g1` and `scalar_inv`, the instance's erasure does not depend on its
annotations, so it is the erasure of one closed instance (`rfl`), and the comparison is decided by
the kernel. For `squeeze_to`, both sides are the transcription `sqYul tm` (`rfl`), and `simp`
compares it with itself.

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
def g1C (L : Layout) : Ctx := ⟨L, [g1Sig], fun _ => none⟩

/-- The context of the squeeze call site: the layout `L`, `squeeze_to` alone. -/
def sqC (L : Layout) (tm : Nat) : Ctx := ⟨L, [sqSig tm], fun _ => none⟩

/-- The context of the `scalar_inv` call site: the layout `L`, `scalar_inv` alone. -/
def siC (L : Layout) : Ctx := ⟨L, [siSig], fun _ => none⟩

/-- Every annotated instance of `common_uncompressed_g1` erases to its table entry's body. -/
theorem g1I_erase (OT : OTable) (i : Nat) : stmtsBeq (emitL OT (g1I i)) g1Sig.2.body = true := by
  rw [show emitL OT (g1I i) = emitL (fun _ => none : OTable) (g1I 0) from rfl,
    show g1Sig.2.body = emitL (fun _ => none : OTable) (g1I 0) from rfl]
  decide +kernel

/-- Every annotated instance of `scalar_inv` erases to its table entry's body. -/
theorem si_erase (OT : OTable) (s : Nat) : stmtsBeq (emitL OT (siI s)) siSig.2.body = true := by
  rw [show emitL OT (siI s) = emitL (fun _ => none : OTable) (siI 0) from rfl,
    show siSig.2.body = emitL (fun _ => none : OTable) (siI 0) from rfl]
  decide +kernel

/-- `squeeze_to`'s printed body (`tm` is `TRANSCRIPT_MPTR`), transcribed. -/
def sqYul (tm : Nat) : List (Stmt EVM.Op) :=
  [.letDecl ["h0"] (some (.builtin .keccak256 [.lit (.number tm),
      .builtin .sub [.var "buf_len", .lit (.number tm)]])),
   .exprStmt (.builtin .mstore [.lit (.number tm), .var "h0"]),
   .letDecl ["r"] (some (.lit (.number frMod))),
   .exprStmt (.builtin .mstore [.var "mptr", .builtin .mod [.var "h0", .var "r"]]),
   .assign ["ret"] (.builtin .add [.lit (.number tm), .lit (.number 32)])]

/-- Every annotated instance of `squeeze_to` erases to its table entry's body. -/
theorem sq_erase (OT : OTable) (tm w ic : Nat) :
    stmtsBeq (emitL OT (squeezeI tm w "ch" ic)) (sqSig tm).2.body = true := by
  rw [show emitL OT (squeezeI tm w "ch" ic) = sqYul tm from rfl,
    show (sqSig tm).2.body = sqYul tm from rfl]
  simp [sqYul, stmtsBeq, stmtBeq, exprBeq, exprsBeq, optionalExprBeq]

end Midfall.Proofs.Coverage
