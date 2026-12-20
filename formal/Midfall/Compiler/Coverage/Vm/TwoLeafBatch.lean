import Midfall.Compiler.Coverage.Vm.TwoLeafInner

/-! The changed inner opening survives outer verification and determines the verdict at the final pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Backend.F1 (Guard)

theorem batch_of_outer (t : Decider.Target) (b : Bool) {d : Guard}
    (wf : d.left.scalars.size = d.left.bases.size ∧ d.right.scalars.size = d.right.bases.size)
    (accepted : d.check (Decider.parameters (model t)) = true) :
    Decider.finalCheck (model t) ((instances b).map frWord) d = b := by
  let g := model t
  let a := carried b
  let challenge := alphaOf (p := r) keccak256 (frWord g.vk.transcriptRepr) g.E.g1
    d.left.eval d.right.eval (a.fullyCollapse #[]).1 (a.fullyCollapse #[]).2
  have hn : challenge ≠ 0 := by
    unfold challenge alphaOf
    dsimp only
    split
    · exact one_ne_zero
    · assumption
  unfold Decider.finalCheck
  rw [show g.cfg.accumulator = some enc from rfl,show g.E.g1 = g1CodecC from rfl]
  dsimp only
  rw [decoded]
  change batchedCheck (Decider.parameters g) challenge d a #[] = b
  apply Bool.eq_iff_iff.mpr
  rw [batchedCheck_eq _ _ _ _ wf,(dualMsm_check_eq _ _).mp accepted,zero_add,
    smul_eq_zero,or_iff_right hn,← kzgAcc_check_eq a (Decider.parameters g) #[]]
  exact (Bool.eq_iff_iff.mp (inner b t))

#assert_axioms batch_of_outer [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
