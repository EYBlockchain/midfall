import Midfall.Compiler.Coverage.Flow.PcsTypeRotations

/-! Every factor of each interpolation basis uses valid distinct temporary names. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Ctx Names prototypes expressionAllowance)
open Source (Body)
open GenAst GenAstPcs

namespace PcsTyping

set_option maxRecDepth 32768
set_option maxHeartbeats 590000

open Syntax.Typing (Name atom main common line expr seq region region_eq seq_append)
open PcsCode (numbered)
open PcsText (Readable stems stem)
variable {s t u : String} {b c : Body} {x y z : E} {γ : Ctx}
    {n i j k p d ar : Nat} {sets : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

variable {e f g : Env} {v : Pool}

open Pcs.Render (rotations)
variable {m a : Nat} {ps : List Int} {rot : Int}

def basisEnv (a m n : Nat) := family (diffEnv a m) "lbasis_" n

theorem basis (h : ps ∈ sets.pointSets) :
    Step d (diffEnv (rotations sets).length ps.length)
      ((enumIdx ps).map (PcsCode.basis (rotations sets) ps)).flatten
      (basisEnv (rotations sets).length ps.length ps.length) := by
  have he : basisEnv (rotations sets).length ps.length 0 =
      diffEnv (rotations sets).length ps.length := family_zero _ _
  rw [← he,← List.flatMap_def]
  apply Step.enum (basisEnv (rotations sets).length ps.length)
  intro i _ x hx
  unfold basisEnv
  have hf : ¬(diffEnv (rotations sets).length ps.length).tags "lbasis_" i := by
    simp [diffEnv,rotEnv,rotBase,family,empty]
  have hi : (basisEnv (rotations sets).length ps.length (i+1)).tags "lbasis_" i :=
    family_cell _ _ (by omega)
  have ht : ∀ j, j < (rotations sets).length →
      (basisEnv (rotations sets).length ps.length (i+1)).tags "rot_pt_" j :=
    fun _ hj => .inr (.inr (family_cell _ _ hj))
  apply Step.append (f := basisEnv (rotations sets).length ps.length (i+1))
  · unfold basisEnv
    rw [family_next]
    exact Step.put (by decide) (family_fresh hf) (number (by decide) (by decide))
  · apply Step.map
    intro y hy
    exact Step.setId (by decide) hi (op31 (by decide) rfl (named (by decide) (by decide) hi)
      (subtract (by decide) (rotRef (by decide) ht (Pcs.Render.rotations_mem.mpr ⟨ps,h,hx⟩))
        (rotRef (by decide) ht (Pcs.Render.rotations_mem.mpr ⟨ps,h,PcsText.others_mem hy⟩)))
      (outer (by decide) (by decide)))

#assert_axioms basis [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
