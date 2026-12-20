import Midfall.Instances.PairingByConstruction
import Midfall.Tools.Done

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend
open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.LoweringV3 Midfall.Generator
open YulSemantics.EVM

open WeierstrassCurve.Affine

/-!
The compressed codec rejects a finite point with zero x-coordinate.
Here the exclusion follows from the group law. This avoids relying on
evaluation of the two large scalar multiplications in the older proof.
-/

/-- When x = 0, doubling has a horizontal tangent, or a vertical one in
the self-inverse case. In both cases the point is killed by six. -/
private theorem six_at_zero (X : W.Point) (h : (ptPair X).1 = 0) : 6 • X = 0 := by
  cases X with
  | zero => exact (show (6 : ℕ) • (0 : W.Point) = 0 from nsmul_zero _)
  | some x y ns =>
    have hx : x = 0 := (ZMod.val_eq_zero x).mp h
    subst x
    by_cases hy : y = W.negY 0 y
    · rw [show (6 : ℕ) = 3 * 2 from rfl, mul_smul, two_nsmul, Point.add_self_of_Y_eq hy]
      exact (show (3 : ℕ) • (0 : W.Point) = 0 from nsmul_zero _)
    · have dbl : Point.some _ _ ns + Point.some _ _ ns = -Point.some _ _ ns := by
        rw [Point.add_self_of_Y_ne' hy, neg_inj, Point.some.injEq, slope_of_Y_ne rfl hy]
        simp [W]
      rw [show (6 : ℕ) = 2 * 3 from rfl, mul_smul, three_nsmul, dbl, add_neg_cancel, smul_zero]

/-- The only r-torsion point with zero x-coordinate in the wire format
is infinity. The encoded (0,0) case is included. -/
theorem x_zero_iff (Q : G₁z) : (g1zPair Q).1 = 0 ↔ Q = 1 := by
  constructor
  · intro hx
    have h₆ := six_at_zero (g1zPoint Q) hx
    have hr := nsmul_blsR_eq_zero (g1zPoint Q) Q.prop
    have hd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h₆)
      (addOrderOf_dvd_of_nsmul_eq_zero hr)
    rw [show Nat.gcd 6 blsR = 1 by decide] at hd
    have h₁ : 1 • g1zPoint Q = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
    rw [one_nsmul] at h₁
    exact Subtype.ext (congrArg Multiplicative.ofAdd h₁)
  · rintro rfl
    exact congrArg Prod.fst g1zPair_one

#assert_axioms x_zero_iff [propext, Classical.choice, Quot.sound] native []

/-- The executable compressed decoder accepts every canonical encoding,
including infinity. -/
theorem compressed (Q : G₁z) :
    g1CodecC.ofCompressed? (g1CodecC.toCompressed Q) = some Q := by
  have h : g1zOfCompressedRaw? (g1zToCompressed Q) = some Q := by
    unfold g1zOfCompressedRaw? g1zToCompressed
    by_cases hQ : Q = 1
    · subst Q
      have hInf : g1zAffine 1 = ⟨true, 0, 0⟩ := by simp [g1zAffine, g1zPair_one]
      rw [hInf, g1Affine_ofCompressed_toCompressed_inf]
      rfl
    · have hf : (g1zAffine Q).isInfinity = false := by rw [g1zAffine_eq_of_ne_one Q hQ]
      have hx : (g1zAffine Q).x.val ≠ 0 := by
        rw [g1zAffine_x_val_of_ne_one Q hQ]
        exact mt (x_zero_iff Q).mp hQ
      rw [g1Affine_ofCompressed_toCompressed_nonInf _ hf (g1zAffine_onCurve_of_ne_one Q hQ) hx]
      simp only [Option.bind, hf, Bool.false_eq_true, ite_false,
        g1zAffine_x_val_of_ne_one Q hQ, g1zAffine_y_val_of_ne_one Q hQ]
      exact g1zOfPair?_g1zPair Q
  change g1zOfCompressed? (g1zToCompressed Q) = some Q
  simp [g1zOfCompressed?, h]

theorem codec : G1CodecLawsV3 g1CodecC :=
  ⟨g1CodecC_laws g1zToCompressed_width, compressed⟩

#assert_axioms codec [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend
