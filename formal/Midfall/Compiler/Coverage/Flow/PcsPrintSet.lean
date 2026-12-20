import Midfall.Compiler.Coverage.Flow.PcsPrintHorner

/-! Horner grouping and lexical scope for each nonempty point set. -/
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

variable {ps : List Int}

theorem scopeRow (h : Printed xs b) :
    Printed ("{" :: (xs ++ ["}"])) [yblock b] := by
  have first : Piece (row "{") ["{"] := Syntax.literal (by decide +kernel)
  have last : Piece (row "}") ["}"] := Syntax.literal (by decide +kernel)
  have hh := (first.append h).append last
  simpa only [Printed,rows,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,
    List.append_nil,body,statement,yblock,Scope.Grammar.braces,List.append_assoc,List.cons_append,
    List.nil_append] using hh

def setComment (i m : Nat) :=
  "// --- set " ++ toString i ++ " (cardinality " ++ toString m ++ ") ---"

theorem setComment_ok (i m : Nat) : Printed [setComment i m] [] := by
  refine comment (cs := " --- set ".toList ++ (toString i).toList ++ " (cardinality ".toList ++
    (toString m).toList ++ ") ---".toList) ?_ ?_
  · exact ((((show Comment " --- set ".toList by decide).append (Comment.decimal i)).append
      (by decide)).append (Comment.decimal m)).append (by decide)
  · simp only [setComment,String.toList_append,List.append_assoc]; kernel_rfl

def setLines (z : Generator.IntermediateSets) (i : Nat) (ps : List Int) :=
  if ps.length == 1 then single i (offset z i) (Pcs.Render.rotPt z (ps.getD 0 0))
  else (enumIdx ps).map (Pcs.Render.difference z) ++
    ((enumIdx ps).map (Pcs.Render.basis z ps)).flatten ++ horner i (offset z i) ps.length

theorem setLines_eq (z : Generator.IntermediateSets) (i : Nat) (ps : List Int) :
    Pcs.Render.row z i ps =
      setComment i ps.length :: "{" :: (setLines z i ps ++ ["}"]) := by
  simp only [Pcs.Render.row,setLines,horner,List.flatMap_def,List.append_assoc]
  split
  · rfl
  · simp only [products,List.append_assoc]
    rfl

theorem set_ok (hz : ps ∈ z.pointSets) (hp : 0 < ps.length)
    (hi : i * wordBytes < 2^256) (hk : (offset z i + ps.length) * wordBytes < 2^256) :
    Printed (Pcs.Render.row z i ps)
      [yblock (pcsSetBlockAst i ps (Pcs.Render.rotations z) (offset z i))] := by
  rw [setLines_eq,PcsCode.set_eq]
  refine skip (setComment_ok _ _) (scopeRow ?_)
  unfold setLines PcsCode.interpolateSet
  split
  · have hx : ps.getD 0 0 ∈ Pcs.Render.rotations z :=
      Pcs.Render.rotations_mem.mpr ⟨_,hz,getD_mem 0 hp⟩
    rw [rotName hx]
    exact single_ok hi
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hk)
      (rotPrinted z _)
  · refine Printed.append (Printed.append ?_ ?_) (horner_ok hi hp hk)
    · apply mapped
      rintro ⟨j,x⟩ hx
      exact difference _ (Pcs.Render.rotations_mem.mpr ⟨_,hz,(List.of_mem_zip hx).2⟩)
    · rw [← List.flatMap_def,← List.flatMap_def]
      apply Printed.flatMap
      rintro ⟨j,x⟩ hx
      exact basis j (List.of_mem_zip hx).2 hz

#assert_axioms set_ok [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
