import Midfall.Compiler.Coverage.Flow.PcsTypeHorner

/-! Distinct scratch names in every interpolation branch and every reversed set. -/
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

def singleEnv (a : Nat) := (((rotEnv a).add "dx0").add "dx0_inv").add "eval"

theorem single (hi : i < 2000) (hk : k ≤ 4000000) (hr : rot ∈ rotations sets) :
    Step d (rotEnv (rotations sets).length)
      (PcsCode.single i k (PcsCode.rotRef (rotations sets) rot))
      (singleEnv (rotations sets).length) := by
  have hf : Static (rotEnv (rotations sets).length).fixed "dx0" := by
    change Static scope4 _; decide +kernel
  have hg : Static ((rotEnv (rotations sets).length).add "dx0").fixed "dx0_inv" := by
    change Static ("dx0" :: scope4) _; decide +kernel
  have hh : Static (((rotEnv (rotations sets).length).add "dx0").add "dx0_inv").fixed "eval" := by
    change Static ("dx0_inv" :: "dx0" :: scope4) _; decide +kernel
  have hx : "x3" ∈ (rotEnv (rotations sets).length).fixed := by change _ ∈ scope4; decide
  have hp : "Q_EVAL_CPTR" ∈ (((rotEnv (rotations sets).length).add "dx0").add "dx0_inv").fixed :=
    by change _ ∈ "dx0_inv" :: "dx0" :: scope4; decide
  have ha : "f_eval" ∈ (singleEnv (rotations sets).length).fixed :=
    by change _ ∈ "eval" :: "dx0_inv" :: "dx0" :: scope4; decide
  have hy : "x2" ∈ (singleEnv (rotations sets).length).fixed :=
    by change _ ∈ "eval" :: "dx0_inv" :: "dx0" :: scope4; decide
  refine Step.cons (Step.bind hf ?_) (Step.cons (Step.bind hg ?_)
    (Step.cons (Step.bind hh ?_) (update ha hy List.mem_cons_self)))
  · exact subtract (by decide) (fixed (by decide) hx)
      (rotRef (by decide) (fun _ hj => family_cell _ _ hj) hr)
  · exact invert (by decide) (fixed (by decide) List.mem_cons_self)
  · exact op31 (by decide) rfl (subtract (by decide) (proofEval (by decide) hi hp)
      (op11 (by decide) rfl (op21 (by decide) rfl (constant (by decide) (by decide +kernel))
        (number (by decide) (offset (by omega)))))) (fixed (by decide) List.mem_cons_self)
      (outer (by decide) (by decide))

theorem perSet (h : Pcs.Indexed 2000 sets) (hi : i < sets.pointSets.length) :
    Step (d+1) (rotEnv (rotations sets).length)
      [yblock (pcsSetBlockAst i (sets.pointSets.getD i []) (rotations sets) (PcsText.offset sets i))]
      (rotEnv (rotations sets).length) := by
  have hx := PcsText.getD_mem [] hi
  obtain ⟨hm,hm'⟩ := h.rows _ hx
  have hi' := hi.trans_le h.width
  have hk := PcsText.offset_le h i
  rw [PcsCode.set_eq,PcsCode.interpolateSet]
  split
  · exact Step.block (single hi' hk
      (Pcs.Render.rotations_mem.mpr ⟨_,hx,PcsText.getD_mem 0 hm⟩))
  · exact Step.block (((differences hx).append (basis hx)).append (horner hi' hm (by omega)))

theorem interpolation (h : Pcs.Indexed 2000 sets) :
    region 62 table main (PcsCode.interpolation sets) = true := by
  have hx : "f_eval" ∈ (rotEnv (rotations sets).length).fixed := by change _ ∈ scope4; decide
  unfold PcsCode.interpolation pcsBlock4Ast
  dsimp only
  refine Step.main (e := rotEnv (rotations sets).length)
    ((((rotStart 61).append (rotLocals h)).append ?_).append (Step.run ?_))
  · apply Step.flatMap
    intro i hi
    exact perSet (d := 60) h (List.mem_range.mp (List.mem_reverse.mp hi))
  · exact op20 (by decide) rfl (constant (by decide) (by decide +kernel)) (fixed (by decide) hx)

#assert_axioms interpolation [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
