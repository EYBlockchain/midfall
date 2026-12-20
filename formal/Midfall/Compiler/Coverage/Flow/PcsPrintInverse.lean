import Midfall.Compiler.Coverage.Flow.PcsPrintBasis

/-! The prefix product and reverse substitution passes of batch inversion. -/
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

theorem getD_mem {α : Type} {xs : List α} (d : α) (h : i < xs.length) : xs.getD i d ∈ xs := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem _

theorem batch_length (m : Nat) : (batch m).length = m + m := by
  simp [batch]

theorem batchSpan (h : s ∈ batch m) : Span s [s] := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact suffix "dx_" (by decide +kernel) j
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact suffix "lbasis_" (by decide +kernel) j

theorem inverseSpan (m i : Nat) : Span (invName m i) [invName m i] := by
  unfold invName
  split
  · exact suffix "dx_inv_" (by decide +kernel) _
  · exact suffix "lbasis_inv_" (by decide +kernel) _

theorem product (h : s ∈ batch m) (i : Nat) :
    Printed ["let bp_" ++ toString i ++ " := mulmod(bp_" ++ toString (i-1) ++ ", " ++ s ++ ", r)"]
      [PcsCode.product (i,s)] := by
  exact (((((suffix "bp_" (by decide +kernel) i).pre "let " (by decide +kernel)).join " := mulmod("
    (by decide +kernel) (suffix "bp_" (by decide +kernel) (i-1))).join ", "
    (by decide +kernel) (batchSpan h)).post ", r)" (by decide +kernel)).line (by
    simp only [String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)

def products (m : Nat) :=
  ["let bp_0 := " ++ (batch m).getD 0 ""] ++ ((enumIdx (batch m)).drop 1).map fun (i, inp) =>
    "let bp_" ++ toString i ++ " := mulmod(bp_" ++ toString (i - 1) ++ ", " ++ inp ++ ", r)"

theorem products_ok (h : 0 < m) : Printed (products m) (PcsCode.prefixProducts m) := by
  unfold products PcsCode.prefixProducts
  refine Printed.append ?_ ?_
  · have hb := batchSpan (getD_mem "" (show 0 < (batch m).length by rw [batch_length]; omega))
    exact (hb.pre "let bp_0 := " (by decide +kernel)).line rfl (by kernel_rfl)
  · apply mapped
    rintro ⟨i,s⟩ hs
    exact product (m := m) (List.of_mem_zip (List.mem_of_mem_drop hs)).2 i

def inverse (m i : Nat) :=
  ["let " ++ invName m i ++ " := mulmod(bq, bp_" ++ toString (i - 1) ++ ", r)",
   "bq := mulmod(bq, " ++ (batch m).getD i "" ++ ", r)"]

theorem inverse_ok (h : i < (batch m).length) :
    Printed (inverse m i) (PcsCode.inverse m i) := by
  unfold inverse PcsCode.inverse
  refine cons ?_ ?_
  · exact ((((inverseSpan m i).pre "let " (by decide +kernel)).join " := mulmod(bq, "
    (by decide +kernel) (suffix "bp_" (by decide +kernel) (i-1))).post ", r)" (by decide +kernel)).line (by
    simp only [String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)
  · exact (((batchSpan (getD_mem "" h)).pre "bq := mulmod(bq, " (by decide +kernel)).post ", r)" (by decide +kernel)).line rfl (by kernel_rfl)

theorem denominator (j : Nat) :
    Printed ["den_inv := mulmod(den_inv, dx_inv_" ++ toString j ++ ", r)"]
      [PcsCode.denominator j] := by
  exact (((suffix "dx_inv_" (by decide +kernel) j).pre "den_inv := mulmod(den_inv, " (by decide +kernel)).post ", r)" (by decide +kernel)).line (by
    simp only [String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)

#assert_axioms products_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms inverse_ok [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
