import Midfall.Compiler.Coverage.Flow.PcsTypeRolling

/-! The block-local rotation table and `x₃` differences refer only to assigned cells. -/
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

def scope4 : List String := ["Q_EVAL_CPTR","f_eval","x3","x2"]

def rotBase : Env := ⟨scope4,empty⟩
def rotEnv (a : Nat) := family rotBase "rot_pt_" a
def diffEnv (a m : Nat) := family (rotEnv a) "dx_" m

theorem rotStart (d : Nat) :
    Step d Env.start
      [ ylet "x2" (yop Op.mload [yvar "X2_MPTR"])
      , ylet "x3" (yop Op.mload [yvar "X3_MPTR"])
      , ylet "f_eval" (ylit 0)
      , ylet "Q_EVAL_CPTR" (yop Op.mload [yvar "Q_EVAL_CPTR_MPTR"]) ] rotBase :=
  Step.cons (Step.bind (by decide +kernel) (op11 (by decide) rfl
    (constant (by decide) (by decide +kernel))))
  (Step.cons (Step.bind (by decide +kernel) (op11 (by decide) rfl
    (constant (by decide) (by decide +kernel))))
  (Step.cons (Step.bind (by decide +kernel) (number (by decide) (by decide)))
    (Step.bind (by decide +kernel) (op11 (by decide) rfl
      (constant (by decide) (by decide +kernel))))))

theorem rotLocals (h : Pcs.Indexed 2000 sets) :
    Step d rotBase ((enumIdx (rotations sets)).map PcsCode.rotLocal)
      (rotEnv (rotations sets).length) := by
  have he : rotEnv 0 = rotBase := family_zero _ _
  rw [← he]
  apply Step.enumerate rotEnv
  intro i hi x _
  have hn := PcsText.rotations_le h
  unfold rotEnv
  rw [family_next]
  exact Step.put (by decide) (family_fresh id)
    (op11 (by decide) rfl (op21 (by decide) rfl
      (constant (by decide) (by decide +kernel)) (number (by decide) (offset (by omega)))))

theorem subtract (hd : d+2 < 64) (hx : Check e (d+1) 1 x) (hy : Check e (d+2) 1 y) :
    Check e d 1 (subFrom x y) :=
  op31 (by omega) rfl hx
    (op21 (by omega) rfl (outer (by omega) (by decide)) hy) (outer (by omega) (by decide))

theorem rotRef (hd : d < 64) (ht : ∀ i, i < (rotations sets).length → e.tags "rot_pt_" i)
    (hx : rot ∈ rotations sets) :
    Check e d 1 (yvar (PcsCode.rotRef (rotations sets) rot)) := by
  rw [PcsCode.rotRef,Pcs.Render.indexOf hx]
  exact named hd (by decide) (ht _ (List.idxOf_lt_length_of_mem hx))

theorem differences (h : ps ∈ sets.pointSets) :
    Step d (rotEnv (rotations sets).length)
      ((enumIdx ps).map (PcsCode.difference (rotations sets)))
      (diffEnv (rotations sets).length ps.length) := by
  have he : diffEnv (rotations sets).length 0 = rotEnv (rotations sets).length := family_zero _ _
  rw [← he]
  apply Step.enumerate (diffEnv (rotations sets).length)
  intro i hi x hx
  have ht : "x3" ∈ (diffEnv (rotations sets).length i).fixed := by change _ ∈ scope4; decide
  unfold diffEnv
  rw [family_next]
  exact Step.put (by decide) (family_fresh (by simp [rotEnv,family,rotBase,empty]))
    (subtract (by decide) (fixed (by decide) ht)
      (rotRef (by decide) (fun _ hj => .inr (family_cell _ _ hj))
        (Pcs.Render.rotations_mem.mpr ⟨ps,h,hx⟩)))

#assert_axioms differences [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
