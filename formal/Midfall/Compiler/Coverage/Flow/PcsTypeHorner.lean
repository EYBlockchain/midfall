import Midfall.Compiler.Coverage.Flow.PcsTypeTerms

/-! Scope for the full batched interpolation path. -/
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

open PcsCode (batch inverse invName)

theorem firstInverse (hm : 0 < m) :
    Step d (bpEnv a m (m+m)) [ylet "bq" (ycall "scalar_inv" [yvar (numbered "bp_" (m+m-1))])]
      (revEnv a m (m+m)) := by
  have hf : Static (bpEnv a m (m+m)).fixed "bq" := by change Static scope4 _; decide +kernel
  rw [revStart]
  exact Step.bind hf (invert (by decide) (named (by decide) (by decide) (family_cell _ _ (by omega))))

theorem allInverses (hm : 0 < m) : Step d (bpEnv a m (m+m))
    ([ylet "bq" (ycall "scalar_inv" [yvar (numbered "bp_" (m+m-1))])] ++
      ((List.range (m+m)).drop 1).reverse.flatMap (inverse m) ++
      [ylet (invName m 0) (yvar "bq")]) (revEnv a m 0) :=
  ((firstInverse hm).append (Step.reverse (revEnv a m) (by omega)
    (fun _ h h' => inverseAt h h'))).append
      (introduce (by omega) (fixed (by decide) List.mem_cons_self))

theorem evaluate (hi : i < 2000) :
    Step d (denEnv a m)
      [ylet "eval" (yop Op.mulmod [PcsCode.proofEval i,yvar "den_inv",yvar "r"])]
      (valueEnv a m) := by
  have hf : Static (denEnv a m).fixed "eval" := by
    change Static ("den_inv" :: "bq" :: scope4) _; decide +kernel
  have hx : "Q_EVAL_CPTR" ∈ (denEnv a m).fixed := by
    change _ ∈ "den_inv" :: "bq" :: scope4; decide
  exact Step.bind hf
    (op31 (by decide) rfl (proofEval (by decide) hi hx)
      (fixed (by decide) List.mem_cons_self) (outer (by decide) (by decide)))

theorem horner (hi : i < 2000) (hm : 0 < m) (hk : k+m ≤ 4002000) :
    Step d (basisEnv a m m) (PcsCode.horner i k m) (termEnv a m m) := by
  have he := prefixProducts (d := d) (a := a) hm
  rw [PcsText.batch_length] at he
  have ht : Step d (valueEnv a m) ((List.range m).flatMap (PcsCode.term k)) (termEnv a m m) := by
    have hx : termEnv a m 0 = valueEnv a m := family_zero _ _
    rw [← hx]
    exact Step.range (termEnv a m) m (fun _ hj => term hj hk)
  have ha : "f_eval" ∈ (termEnv a m m).fixed := by
    change _ ∈ "eval" :: "den_inv" :: "bq" :: scope4; decide
  have hx : "x2" ∈ (termEnv a m m).fixed := by
    change _ ∈ "eval" :: "den_inv" :: "bq" :: scope4; decide
  have hh := ((((he.append (allInverses hm)).append (denom hm)).append
    (evaluate hi)).append ht).append (update ha hx List.mem_cons_self)
  simp only [PcsCode.horner,PcsText.batch_length,List.append_assoc] at hh ⊢
  exact hh

#assert_axioms horner [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
