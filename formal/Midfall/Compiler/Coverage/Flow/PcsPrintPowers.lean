import Midfall.Compiler.Coverage.Flow.PcsBraces

/-! The optional x1 power loop, including the truncation mask. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E)
open Source (Body Toks)
open Scope.Grammar (body expression statement)
open GenAst GenAstPcs

namespace PcsText

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open Coverage.Syntax (Piece Fenced Comment Numeral projected pieceCheck enclosed)
open Coverage.Syntax.Pcs (Printed row rows)
open Backend.Lex (Chars)
open Backend
variable {s t u : String} {ts us : Toks} {b : Body} {xs ys : List String}
    {n i j k p : Nat} {z : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

theorem mask_eq : truncMaskExpr = ylit 340282366920938463463374607431768211455 := by
  rw [truncMaskExpr,hexLiteral,hexVal,String.foldl_eq_foldl_toList,String.Slice.toString_eq,
    String.toList_copy_drop]
  kernel_rfl

theorem powersComment (n : Nat) :
    Printed ["// pre-compute " ++ toString n ++ " x1 power(s)"] [] := by
  refine comment (((show Comment " pre-compute ".toList by decide).append (Comment.decimal n)).append
    (show Comment " x1 power(s)".toList by decide)) ?_
  simp only [String.toList_append,List.append_assoc]
  rfl

theorem powers (n : Nat) (tr : Bool) (h : n ≤ 2^128) :
    Printed (Pcs.Render.powers n tr) (pcsBlock2Ast n tr) := by
  unfold Pcs.Render.powers pcsBlock2Ast
  refine Printed.append (skip (powersComment _) (literal (by decide +kernel))) ?_
  split
  · simp only [List.cons_append,List.nil_append]
    refine consOf (by decide +kernel) (consOf (by decide +kernel) ?_)
    have hn : n - 1 < 2^256 := by omega
    refine loop (xs := ["    p := add(p, " ++ hashHex wordBytes ++ ")",
      "    acc := mulmod(acc, x1, r)", if tr then "    mstore(p, and(acc, " ++ truncMask128 ++ "))"
      else "    mstore(p, acc)"]) ?_ ?_
    · exact (((hashed hn).pre "for { let i := 0 } lt(i, " (by decide +kernel)).post
        ") { i := add(i, 1) } {" (by decide +kernel)).header rfl (by kernel_rfl)
    · rw [mask_eq]
      cases tr <;> exact literal (by decide +kernel)
  · exact Printed.nil

#assert_axioms powers [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
