import Midfall.Compiler.Coverage.Vm.TwoLeafTable

/-! Reduce the verifier’s actual KZG guard to the two affine values in the public test setup. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Backend.F1 (Guard)

theorem left_value (p : G₁z) (m : Backend.F1.Fast.MSM)
    (hs : m.scalars.toList = [1]) (hb : m.bases.toList.map g1zPair = [g1zPair p]) :
    m.eval = p := by
  have hb' : m.bases.toList = [p] :=
    List.map_injective_iff.mpr Backend.F1.Fast.pair_injective hb
  have ha : m.bases = #[p] := Array.toList_inj.mp hb'
  unfold MSMKZG.eval
  erw [ite_eq_left hs,ha]
  rfl

theorem base_pair (p : G₁z) :
    pairingC.e (Additive.ofMul p) (Additive.ofMul (g2foldExp 1)) = Additive.ofMul p := by
  change ((1 : ℕ) : ZMod blsR) • Additive.ofMul p = _
  rw [Nat.cast_one,one_smul]

theorem scaled_pair (τ : Fr r) (p : G₁z) :
    pairingC.e (Additive.ofMul p) (Additive.ofMul (Multiplicative.ofAdd τ)) =
      Additive.ofMul (gsmul τ p) := rfl

theorem check_at (τ : Fr r) (d : Guard) :
    d.check (ParamsVerifierKZG.ofParams (g2foldExp 1) (Multiplicative.ofAdd τ)) = true ↔
      gsmul τ d.left.eval = d.right.eval := by
  unfold DualMSM.check
  rw [LoweringV2.Blocks.FinalPairing.fp_decideBool_true]
  change Additive.toMul
    (pairingC.e (Additive.ofMul d.left.eval) (Additive.ofMul (Multiplicative.ofAdd τ)) +
     pairingC.e (Additive.ofMul d.right.eval) (Additive.ofMul (g2foldExp 1)⁻¹)) = 1 ↔ _
  rewrite [ofMul_inv,LinearMap.map_neg,toMul_eq_one,base_pair,scaled_pair,← sub_eq_add_neg,
    sub_eq_zero]
  exact Additive.ofMul.injective.eq_iff

theorem check_iff (t : Decider.Target) (d : Guard) :
    d.check (Decider.parameters (model t)) = true ↔ gsmul testScalar d.left.eval = d.right.eval :=
  check_at testScalar d

theorem check_pairs (t : Decider.Target) (d : Guard) (v : Backend.F1.Fast.Advice) :
    d.check (Decider.parameters (model t)) = true ↔
    Backend.F1.Fast.mul testScalar.val (g1zPair d.left.eval) v = g1zPair d.right.eval := by
  exact (check_iff t d).trans (Backend.F1.Fast.pair_injective.eq_iff.symm.trans
    (Eq.to_iff (congrArg (fun z => z = g1zPair d.right.eval)
      (Backend.F1.Fast.pair_smul testScalar d.left.eval v))))

#assert_axioms left_value [propext, Classical.choice, Quot.sound] native []
#assert_axioms base_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms scaled_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_pairs [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
