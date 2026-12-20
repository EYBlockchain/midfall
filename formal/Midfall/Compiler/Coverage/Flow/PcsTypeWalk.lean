import Midfall.Compiler.Coverage.Flow.PcsTypeSweep

/-! Scope and arity of both dynamic rotation walks. -/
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

def walkEnv : Env := ⟨["x_pow_of_omega","omega_inv","omega","x"],empty⟩

theorem walkHead :
    Step 61 Env.start
      [ylet "x" (yop Op.mload [yvar "X_MPTR"]),ylet "omega" (yop Op.mload [yvar "OMEGA_MPTR"]),
       ylet "omega_inv" (yop Op.mload [yvar "OMEGA_INV_MPTR"]),ylet "x_pow_of_omega" (yvar "x")]
      walkEnv := by
  refine Step.cons (Step.bind (by decide +kernel) ?_)
    (Step.cons (Step.bind (by decide +kernel) ?_)
      (Step.cons (Step.bind (by decide +kernel) ?_) (Step.bind (by decide +kernel) ?_)))
  · exact op11 (by decide) rfl (constant (by decide) (by decide +kernel))
  · exact op11 (by decide) rfl (constant (by decide) (by decide +kernel))
  · exact op11 (by decide) rfl (constant (by decide) (by decide +kernel))
  · exact fixed (by decide) (by decide)

theorem walkStep_ok (hs : s ∈ walkEnv.fixed) :
    Step 61 walkEnv [walkStep s] walkEnv := by
  refine Step.assign (.fix (by decide)) (by decide) ?_
  exact op31 (by decide) rfl (fixed (by decide) (by decide)) (fixed (by decide) hs)
    (outer (by decide) (by decide))

theorem walkStore {rs : List Int} (hr : rs.length ≤ 4000000) (x : Int) :
    Step 61 walkEnv
      (((rs.findIdx? fun r => r == x).map fun i =>
        mstoreAdd "ROT_POINTS_MPTR" (i * wordBytes) (yvar "x_pow_of_omega")).toList) walkEnv := by
  cases hx : rs.findIdx? fun r => r == x with
  | none => exact .nil
  | some i =>
    have hi : i < rs.length := (List.findIdx?_eq_some_iff_getElem.mp hx).1
    have hu : i * wordBytes < 2^256 := by change i*32 < _; omega
    exact Step.run (op20 (by decide) rfl
      (op21 (by decide) rfl (constant (by decide) (by decide +kernel)) (number (by decide) hu))
      (fixed (by decide) (by decide)))

theorem walk (h : Pcs.Indexed 2000 sets) :
    region 62 table main (PcsCode.walk sets) = true := by
  have hl := PcsText.rotations_le h
  simp only [PcsCode.walk,pcsBlock1Ast,Bool.false_eq_true,ite_false,List.append_nil]
  apply Step.main (e := walkEnv)
  refine Step.append (f := walkEnv) (Step.append (walkHead.append (walkStore hl 0)) ?_) ?_
  · apply Step.flatMap
    intro r _
    exact (walkStep_ok (by decide)).append (walkStore hl r)
  · split
    · refine Step.append (Step.assign (.fix (by decide)) (by decide) (fixed (by decide) (by decide))) ?_
      apply Step.flatMap
      intro r _
      exact (walkStep_ok (by decide)).append (walkStore hl r)
    · exact .nil

#assert_axioms walk [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
