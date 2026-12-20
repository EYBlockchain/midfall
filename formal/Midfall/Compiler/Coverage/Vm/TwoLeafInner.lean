import Midfall.Compiler.Coverage.Vm.TwoLeafCarried

/-! The unchanged statement has two distinct accumulator suffixes. The changed opening fails the inner equation. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Lean

theorem changed_opening :
    statement true = statement false ∧
    (instances true).extract 4 16 ≠ (instances false).extract 4 16 := by decide +kernel

theorem collapsed (b : Bool) :
    (carried b).fullyCollapse #[] = (leftPoint b,rightPoint b) := by
  have single {G : Type} [Group G] [PrimeOrderWith G r]
      [Module (ZMod r) (Additive G)] (x : G) :
      AccMsm.eval (p := r) ⟨#[x],#[1],#[]⟩ #[] = x := by
    simp [AccMsm.eval,msmSpecific,gsmul_one]
  simp only [KzgAcc.fullyCollapse,carried,single (G := G₁z)]

local syntax "innerScale%" num : term
local elab_rules : term
  | `(innerScale% $b:num) =>
    return toExpr (Backend.F1.Fast.advice testScalar.val (carriedLeft (b.getNat = 1)))

def innerAdvice : Bool → Backend.F1.Fast.Advice
  | true => innerScale% 1
  | false => innerScale% 0

theorem carried_pair (b : Bool) :
    Backend.F1.Fast.mul testScalar.val (carriedLeft b) (innerAdvice b) = carriedRight b ↔
      b = true := by cases b <;> decide +kernel

theorem carried_equality (b : Bool) :
    gsmul testScalar (leftPoint b) = rightPoint b ↔ b = true := by
  have hl := (Backend.F1.Fast.pair_smul testScalar (leftPoint b) (innerAdvice b)).trans
    (congrArg (fun q => Backend.F1.Fast.mul testScalar.val q (innerAdvice b)) (carried_coords b).1)
  exact Backend.F1.Fast.pair_injective.eq_iff.symm.trans
    ((Eq.to_iff (congrArg₂ Eq hl (carried_coords b).2)).trans (carried_pair b))

theorem inner (b : Bool) (t : Decider.Target) :
    (carried b).check (Decider.parameters (model t)) #[] = b := by
  apply Bool.eq_iff_iff.mpr
  rw [kzgAcc_check_eq (carried b) (Decider.parameters (model t)) #[]]
  let pair := (carried b).fullyCollapse #[]
  change pairingC.e (Additive.ofMul pair.1) (Additive.ofMul (Multiplicative.ofAdd testScalar)) +
    pairingC.e (Additive.ofMul pair.2) (Additive.ofMul (g2foldExp 1)⁻¹) = 0 ↔ _
  rw [ofMul_inv,LinearMap.map_neg,base_pair,scaled_pair,← sub_eq_add_neg,sub_eq_zero,
    Additive.ofMul.injective.eq_iff]
  unfold pair
  rw [collapsed]
  exact carried_equality b

#assert_axioms changed_opening [propext, Classical.choice, Quot.sound] native []
#assert_axioms collapsed [propext, Classical.choice, Quot.sound] native []
#assert_axioms carried_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms carried_equality [propext, Classical.choice, Quot.sound] native []
#assert_axioms inner [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
