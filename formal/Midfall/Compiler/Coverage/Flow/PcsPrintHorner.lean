import Midfall.Compiler.Coverage.Flow.PcsPrintInverse

/-! Lexical agreement of the singleton and general Horner contribution. -/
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

open PcsCode (numbered invName batch)
variable {m : Nat}

def update := "f_eval := addmod(mulmod(f_eval, x2, r), eval, r)"

def calldata (i : Nat) := "calldataload(add(Q_EVAL_CPTR, " ++ hashHex (i * wordBytes) ++ "))"

def single (i k : Nat) (pt : String) :=
  let ev := "mload(add(Q_EVAL_SET_MPTR, " ++ hashHex (k * wordBytes) ++ "))"
  ["let dx0 := addmod(x3, sub(r, " ++ pt ++ "), r)",
   "let dx0_inv := scalar_inv(dx0)",
   "let eval := mulmod(addmod(" ++ calldata i ++ ", sub(r, " ++ ev ++ "), r), dx0_inv, r)",
   update]

theorem single_ok (hi : i * wordBytes < 2^256) (hk : k * wordBytes < 2^256)
    (h : Span s [s]) : Printed (single i k s) (PcsCode.single i k s) := by
  unfold single PcsCode.single
  refine cons ?_ (consOf (by decide +kernel) (cons ?_ (literal (by decide +kernel))))
  · exact (((h).pre "let dx0 := addmod(x3, sub(r, " (by decide +kernel)).post "), r)" (by decide +kernel)).line rfl (by kernel_rfl)
  · exact ((((hashed hi).pre "let eval := mulmod(addmod(calldataload(add(Q_EVAL_CPTR, " (by decide +kernel)).join ")), sub(r, mload(add(Q_EVAL_SET_MPTR, "
    (by decide +kernel) (hashed hk)).post "))), r), dx0_inv, r)" (by decide +kernel)).line (by
    simp only [calldata,String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)

def horner (i k m : Nat) :=
  let n := (batch m).length
  products m ++ ["let bq := scalar_inv(bp_" ++ toString (n-1) ++ ")"] ++
  ((List.range n).drop 1).reverse.flatMap (inverse m) ++ ["let " ++ invName m 0 ++ " := bq"] ++
  (["let den_inv := dx_inv_0"] ++ ((List.range m).drop 1).map
    (fun j => "den_inv := mulmod(den_inv, dx_inv_" ++ toString j ++ ", r)")) ++
  ["let eval := mulmod(" ++ calldata i ++ ", den_inv, r)"] ++
  (List.range m).flatMap (Pcs.Render.term k) ++ [update]

theorem horner_ok (hi : i * wordBytes < 2^256) (hm : 0 < m)
    (hk : (k + m) * wordBytes < 2^256) :
    Printed (horner i k m) (PcsCode.horner i k m) := by
  simp only [horner,PcsCode.horner]
  refine Printed.append (Printed.append (Printed.append (Printed.append
    (Printed.append (Printed.append (Printed.append
      (products_ok hm) ?_) ?_) ?_) ?_) ?_) ?_) (literal (by decide +kernel))
  · exact (((suffix "bp_" (by decide +kernel) ((batch m).length-1)).pre "let bq := scalar_inv(" (by decide +kernel)).post ")" (by decide +kernel)).line (by
    simp only [String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)
  · apply Printed.flatMap
    exact fun _ h => inverse_ok (List.mem_range.mp (List.mem_of_mem_drop (List.mem_reverse.mp h)))
  · exact (((inverseSpan m 0).pre "let " (by decide +kernel)).join " := "
    (by decide +kernel) (identifier (s := "bq") (by decide))).line (by
    simp only [String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)
  · refine Printed.append ?_ (mapped _ (fun j _ => denominator j))
    rw [invName,ite_eq_left hm]
    exact literal (by decide +kernel)
  · exact (((hashed hi).pre "let eval := mulmod(calldataload(add(Q_EVAL_CPTR, " (by decide +kernel)).post ")), den_inv, r)" (by decide +kernel)).line (by
    simp only [calldata,String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)
  · apply Printed.flatMap
    exact fun j hj => term k j (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (List.mem_range.mp hj).le k)) hk)

#assert_axioms single_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms horner_ok [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
