import Midfall.Compiler.Coverage.Vm.TwoLeafCarried

/-! Independent affine checks of the two batched points for each recorded challenge. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Lean Backend.F1

def mix (x : Fr r) (p q : Fast.Pair) (w : Fast.Advice × Nat) : Fast.Pair :=
  affineAdd (Fast.ops w.2) p (Fast.mul x.val q w.1)

theorem mix_pair (x : Fr r) (p q : G₁z) (w : Fast.Advice × Nat) :
    g1zPair (p * gsmul x q) = mix x (g1zPair p) (g1zPair q) w := by
  refine (Fast.pair_add p (gsmul x q) w.2).trans ?_
  exact congrArg (affineAdd (Fast.ops w.2) (g1zPair p)) (Fast.pair_smul x q w.1)

private def suggest (x : Fr r) (p q : Fast.Pair) : Fast.Advice × Nat :=
  let a := Fast.advice x.val q
  (a,Fast.slopeAdvice p (Fast.mul x.val q a))

local syntax "outerMix%" num num : term
local elab_rules : term
  | `(outerMix% $b:num $s:num) => do
    let choose := b.getNat == 1
    let p := if s.getNat = 0 then outerLeft else outerRight
    let q := if s.getNat = 0 then carriedLeft else carriedRight
    return toExpr (suggest (alphaWord choose : Fr r) (p choose) (q choose))

def mixLeft : Bool → Fast.Advice × Nat
  | true => outerMix% 1 0
  | false => outerMix% 0 0

def mixRight : Bool → Fast.Advice × Nat
  | true => outerMix% 1 1
  | false => outerMix% 0 1

theorem mix_checked (b : Bool) :
    mix (alphaWord b : Fr r) (outerLeft b) (carriedLeft b) (mixLeft b) = batchedLeft b ∧
    mix (alphaWord b : Fr r) (outerRight b) (carriedRight b) (mixRight b) = batchedRight b := by
  cases b <;> decide +kernel

theorem batchedLeft_pair (b : Bool) {L : G₁z} (hL : g1zPair L = outerLeft b) :
    g1zPair (L * gsmul (alphaWord b : Fr r) (leftPoint b)) = batchedLeft b := by
  refine (mix_pair _ _ _ (mixLeft b)).trans ?_
  rw [hL,(carried_coords b).1]
  exact (mix_checked b).1

theorem batchedRight_pair (b : Bool) {R : G₁z} (hR : g1zPair R = outerRight b) :
    g1zPair (R * gsmul (alphaWord b : Fr r) (rightPoint b)) = batchedRight b := by
  refine (mix_pair _ _ _ (mixRight b)).trans ?_
  rw [hR,(carried_coords b).2]
  exact (mix_checked b).2

#assert_axioms mix_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms mix_checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms batchedLeft_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms batchedRight_pair [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
