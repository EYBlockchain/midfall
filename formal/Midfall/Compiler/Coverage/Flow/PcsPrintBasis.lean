import Midfall.Compiler.Coverage.Flow.PcsCodeInterpolation
import Midfall.Compiler.Coverage.Flow.PcsPrintEvaluation

/-! Interpolation locals, rotation lookups and basis products. -/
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

open PcsCode (numbered rotRef)
variable {rs ps : List Int} {x : Int}

theorem rotLocal (j : Nat) (x : Int) (h : j * wordBytes < 2^256) :
    Printed [Pcs.Render.rotLocal (j,x)] [PcsCode.rotLocal (j,x)] := by
  exact ((((suffix "rot_pt_" (by decide +kernel) j).pre "let " (by decide +kernel)).join " := mload(add(ROT_POINTS_MPTR, "
    (by decide +kernel) (hashed h)).post "))" (by decide +kernel)).line (by
    simp only [Pcs.Render.rotLocal,String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)

theorem rotName (h : x ∈ Pcs.Render.rotations z) :
    rotRef (Pcs.Render.rotations z) x = Pcs.Render.rotPt z x := by
  rw [rotRef,Pcs.Render.indexOf h]
  rfl

theorem rotPrinted (z : Generator.IntermediateSets) (x : Int) :
    Span (Pcs.Render.rotPt z x) [Pcs.Render.rotPt z x] :=
  suffix "rot_pt_" (by decide +kernel) _

theorem difference (j : Nat) (h : x ∈ Pcs.Render.rotations z) :
    Printed [Pcs.Render.difference z (j,x)]
      [PcsCode.difference (Pcs.Render.rotations z) (j,x)] := by
  rw [PcsCode.difference,rotName h]
  exact ((((suffix "dx_" (by decide +kernel) j).pre "let " (by decide +kernel)).join " := addmod(x3, sub(r, "
    (by decide +kernel) (rotPrinted z x)).post "), r)" (by decide +kernel)).line (by
    simp only [Pcs.Render.difference,String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)

theorem factor (j : Nat) (z : Generator.IntermediateSets) (x y : Int) :
    Printed [Pcs.Render.factor j (Pcs.Render.rotPt z x) (Pcs.Render.rotPt z y)]
      [PcsCode.factor j (Pcs.Render.rotPt z x) (Pcs.Render.rotPt z y)] := by
  exact (((((suffix "lbasis_" (by decide +kernel) j).join " := mulmod("
    (by decide +kernel) (suffix "lbasis_" (by decide +kernel) j)).join ", addmod("
    (by decide +kernel) (rotPrinted z x)).join ", sub(r, "
    (by decide +kernel) (rotPrinted z y)).post "), r), r)" (by decide +kernel)).line (by
    simp only [Pcs.Render.factor,String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)

theorem others_mem (h : x ∈ Pcs.Render.others ps j) : x ∈ ps := by
  obtain ⟨⟨k,y⟩,hmem,he⟩ := List.mem_filterMap.mp h
  dsimp only at he
  split at he
  · contradiction
  · cases he; exact (List.of_mem_zip hmem).2

theorem basis (j : Nat) (h : x ∈ ps) (hz : ps ∈ z.pointSets) :
    Printed (Pcs.Render.basis z ps (j,x))
      (PcsCode.basis (Pcs.Render.rotations z) ps (j,x)) := by
  have hs {y : Int} (hy : y ∈ ps) : y ∈ Pcs.Render.rotations z :=
    Pcs.Render.rotations_mem.mpr ⟨_,hz,hy⟩
  simp only [Pcs.Render.basis,PcsCode.basis]
  refine Printed.append ?_ ?_
  · exact (((suffix "lbasis_" (by decide +kernel) j).pre "let " (by decide +kernel)).join " := "
    (by decide +kernel) (decimal (n := 1) (by decide))).line (by
    simp only [String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)
  · apply mapped
    intro y hy
    rw [rotName (hs h),rotName (hs (others_mem hy))]
    exact factor _ _ _ _

theorem term (k j : Nat) (h : (k+j) * wordBytes < 2^256) :
    Printed (Pcs.Render.term k j) (PcsCode.term k j) := by
  unfold Pcs.Render.term PcsCode.term
  refine cons ?_ ?_
  · exact ((((((suffix "term_" (by decide +kernel) j).pre "let " (by decide +kernel)).join " := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, "
    (by decide +kernel) (hashed h)).join ")), "
    (by decide +kernel) (suffix "dx_inv_" (by decide +kernel) j)).join ", r), "
    (by decide +kernel) (suffix "lbasis_inv_" (by decide +kernel) j)).post ", r)" (by decide +kernel)).line (by
    simp only [String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)
  · exact (((suffix "term_" (by decide +kernel) j).pre "eval := addmod(eval, sub(r, " (by decide +kernel)).post "), r)" (by decide +kernel)).line (by
    simp only [String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)

#assert_axioms basis [propext, Classical.choice, Quot.sound] native []
#assert_axioms term [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
