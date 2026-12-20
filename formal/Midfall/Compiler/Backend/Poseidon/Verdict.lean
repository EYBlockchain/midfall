import Midfall.Compiler.Backend.Poseidon.Table
import Midfall.Compiler.Backend.Poseidon.Inner

/-!
Connect the observed native preparation and checked group arithmetic.
In the public exponent model the pairing equation states equality of the
right MSM and the opening point scaled by the disclosed setup scalar.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1verdictModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1verdictModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

open Solidity

abbrev Guard := DualMSM (Fr r) G₁z G2fold G₁z

def observed (p : G₁z) (xs : List Fast.Scaled) : Result → Bool
  | .error _ => false
  | .ok (d,t) => decide (t.buffer.size = t.pos ∧ d.left.scalars.toList = [1] ∧
      d.left.bases.toList.map g1zPair = [g1zPair p] ∧ Fast.rows d.right = xs.map Fast.Scaled.row)

private theorem left_eval (p : G₁z) (m : Fast.MSM)
    (hs : m.scalars.toList = [1]) (hb : m.bases.toList.map g1zPair = [g1zPair p]) :
    m.eval = p := by
  have hb' : m.bases.toList = [p] := List.map_injective_iff.mpr Fast.pair_injective hb
  have ha : m.bases = #[p] := Array.toList_inj.mp hb'
  unfold MSMKZG.eval
  erw [ite_eq_left hs,ha]
  rfl

private theorem gen_pair (P : G₁z) :
    pairingC.e (Additive.ofMul P) (Additive.ofMul (g2foldExp 1)) = Additive.ofMul P := by
  change ((1 : ℕ) : ZMod blsR) • Additive.ofMul P = _
  rw [Nat.cast_one, one_smul]

private theorem tau_pair (P : G₁z) :
    pairingC.e (Additive.ofMul P) (Additive.ofMul (Multiplicative.ofAdd trapdoor)) =
      Additive.ofMul (gsmul trapdoor P) := rfl

theorem check_iff (d : Guard) :
    d.check params = true ↔ gsmul trapdoor d.left.eval = d.right.eval := by
  unfold DualMSM.check
  rw [LoweringV2.Blocks.FinalPairing.fp_decideBool_true]
  change Additive.toMul
    (pairingC.e (Additive.ofMul d.left.eval) (Additive.ofMul (Multiplicative.ofAdd trapdoor)) +
     pairingC.e (Additive.ofMul d.right.eval) (Additive.ofMul (g2foldExp 1)⁻¹)) = 1 ↔ _
  rewrite [ofMul_inv, LinearMap.map_neg, toMul_eq_one, gen_pair, tau_pair, ← sub_eq_add_neg,
    sub_eq_zero]
  exact Additive.ofMul.injective.eq_iff

theorem classify (p : G₁z) (xs : List Fast.Scaled) (a : List Nat) (v : Fast.Advice)
    (r₀ : Result) (h : observed p xs r₀ = true) :
    verifyShape params r₀ = .ok () ↔ equation p xs a v := by
  cases r₀ with
  | error _ => cases h
  | ok g =>
    obtain ⟨d,t⟩ := g
    simp only [observed,decide_eq_true_eq] at h
    obtain ⟨ht,hs,hb,hr⟩ := h
    have he : d.check params = true ↔ equation p xs a v := by
      have hl := (congrArg (fun q => g1zPair (gsmul trapdoor q)) (left_eval p d.left hs hb)).trans
        (Fast.pair_smul trapdoor p v)
      have hq := Fast.eval_checked d.right xs a hr
      exact (check_iff d).trans (Fast.pair_injective.eq_iff.symm.trans
        (Eq.to_iff (congrArg₂ Eq hl hq)))
    constructor
    · intro h
      obtain ⟨_,_,h,_,hc⟩ := verifyShape_ok h
      cases h
      exact he.mp hc
    · intro h
      exact verifyShape_ok_of rfl ((assertEmpty_ok_iff t).mpr ht) (he.mpr h)

theorem verdict (b : Bytes) (p : G₁z) (xs : List Fast.Scaled) (a : List Nat) (v : Fast.Advice)
    (h : observed p xs (preparedFast.val b) = true) :
    Native input b u ↔ equation p xs a v := by
  change request.verify b u = .ok () ↔ _
  rw [← evaluation,preparedFast.property]
  exact classify _ _ _ _ _ h

#assert_axioms verdict [propext, Classical.choice, Quot.sound] native []

end F1
end Midfall.CheckedGenerator.Backend
