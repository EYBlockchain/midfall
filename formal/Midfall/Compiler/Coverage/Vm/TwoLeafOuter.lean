import Midfall.Compiler.Coverage.Vm.TwoLeafRight
import Midfall.Compiler.Coverage.Vm.TwoLeafGuard

/-! Both outer guards pass the exact public test pairing check, including the changed inner opening case. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Backend.F1 (Guard)

/-- The only transcript hypotheses are the actual prepared bases and
scalars. Multiplications, sums and the test setup relation were checked
independently for each of the two exports. -/
theorem outer_checked (b : Bool) (t : Decider.Target) {d : Guard}
    (hs : d.left.scalars.toList = [1])
    (hb : d.left.bases.toList.map g1zPair = [g1zPair (opening b)])
    (hr : Backend.F1.Fast.rows d.right = (right b).map Backend.F1.Fast.Scaled.row) :
    d.check (Decider.parameters (model t)) = true ∧
      g1zPair d.left.eval = outerLeft b ∧ g1zPair d.right.eval = outerRight b := by
  have hl := (congrArg g1zPair (left_value _ _ hs hb)).trans (opening_eq b)
  have he := hr.trans (checked_rows b).symm
  have hq := (Backend.F1.Fast.eval_checked _ _ (sums b) he).trans (right_pair b)
  refine ⟨(check_pairs t d (leftAdvice b)).mpr ?_,hl,hq⟩
  rw [hl]
  exact (left_scaled b).trans hq.symm

#assert_axioms outer_checked [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
