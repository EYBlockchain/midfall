import Midfall.Compiler.Coverage.Flow.PcsPrintGroups

/-! The x4 power walk and scalar evaluation accumulator, with both challenge modes. -/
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

def x4 (n : Nat) (tr : Bool) :=
  (if tr then ["let x4_pow_full := 1"] else ["let x4_pow_0 := 1"]) ++
    (List.range n).flatMap fun k =>
      let s := k + 1
      if tr then
        ["x4_pow_full := mulmod(x4_pow_full, x4, r)",
         "let x4_pow_" ++ toString s ++ " := and(x4_pow_full, " ++ truncMask128 ++ ")"]
      else ["let x4_pow_" ++ toString s ++ " := mulmod(x4_pow_" ++ toString (s - 1)
              ++ ", x4, r)"]

def vLines (n : Nat) :=
  ["let v := calldataload(Q_EVAL_CPTR)"] ++ (((List.range n).drop 1).map fun s =>
    "v := addmod(v, mulmod(calldataload(add(Q_EVAL_CPTR, " ++ hashHex (s * wordBytes)
      ++ ")), x4_pow_" ++ toString s ++ ", r), r)") ++
  ["v := addmod(v, mulmod(mload(F_EVAL_MPTR), x4_pow_" ++ toString n ++ ", r), r)"]

theorem x4_ok (n : Nat) (tr : Bool) : Printed (x4 n tr) (pcsX4PowersAst n tr) := by
  unfold x4 pcsX4PowersAst
  refine Printed.append ?_ ?_
  · cases tr <;> exact literal (by decide +kernel)
  · apply Printed.flatMap
    intro k _
    dsimp only
    split
    · rw [mask_eq]
      refine consOf (by decide +kernel) ?_
      exact (((suffix "x4_pow_" (by decide +kernel) (k+1)).pre "let " (by decide +kernel)).post " := and(x4_pow_full, 0xffffffffffffffffffffffffffffffff)" (by decide +kernel)).line (by
        simp only [truncMask128,String.toList_append,List.append_assoc]
        kernel_rfl) (by kernel_rfl)
    · exact ((((suffix "x4_pow_" (by decide +kernel) (k+1)).pre "let " (by decide +kernel)).join " := mulmod("
        (by decide +kernel) (suffix "x4_pow_" (by decide +kernel) (k+1-1))).post ", x4, r)" (by decide +kernel)).line (by
        simp only [String.toList_append,List.append_assoc]
        kernel_rfl) (by kernel_rfl)

theorem vLines_ok (hn : n ≤ 2000) : Printed (vLines n) (pcsVLinesAst n) := by
  unfold vLines pcsVLinesAst
  refine Printed.append (Printed.append (literal (by decide +kernel)) ?_) ?_
  · apply mapped
    intro i hi
    have h := List.mem_range.mp (List.mem_of_mem_drop hi)
    have he : i * wordBytes < 2^256 := by change i * 32 < _; omega
    exact ((((hashed he).pre "v := addmod(v, mulmod(calldataload(add(Q_EVAL_CPTR, " (by decide +kernel)).join ")), "
    (by decide +kernel) (suffix "x4_pow_" (by decide +kernel) i)).post ", r), r)" (by decide +kernel)).line (by
    simp only [String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)
  · exact (((suffix "x4_pow_" (by decide +kernel) n).pre "v := addmod(v, mulmod(mload(F_EVAL_MPTR), " (by decide +kernel)).post ", r), r)" (by decide +kernel)).line (by
    simp only [String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)

theorem head (n : Nat) : Printed
    ["// build final_com and v (KZG single-opening proof, fused MSM)",
    "// final MSM input length from circuit/VK shape: " ++ toString n ++ " term(s)",
    "let x4 := mload(X4_MPTR)", "let lin_x_split := mload(QUOTIENT_MPTR)",
    "let lin_one_minus_x_n := mload(add(QUOTIENT_MPTR, " ++ hashHex wordBytes ++ "))",
    "let Q_EVAL_CPTR := mload(Q_EVAL_CPTR_MPTR)"] PcsCode.head := by
  refine skip (literal (by decide +kernel)) (skip ?_ (literal (by decide +kernel)))
  refine comment (((show Comment " final MSM input length from circuit/VK shape: ".toList by decide).append
    (Comment.decimal n)).append (show Comment " term(s)".toList by decide)) ?_
  simp only [String.toList_append,List.append_assoc]
  rfl

#assert_axioms x4_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms vLines_ok [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
