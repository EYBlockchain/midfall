import Midfall.Proofs.Witness.Curves

/-!
# The affine formulas of the byte model are mathlib's group law, over any field

## Purpose

`Midfall/Spec/Externals.lean` computes with curve points through a record of functions
(`FieldOps`) and never mentions a field or a curve. This file proves, once for both groups, that
these functions compute the group law of `Y² = X³ + b` in mathlib whenever the record computes
the operations of a field.

## Main definitions

* `Models F val b`: the record `F` computes in the field `K`, an element `x` being written `val x`.
* `xy val P`: the coordinates of `P` as the model writes them, `(0, 0)` for infinity.

## Main statements

* `Models.xy_onCurve`, `Models.xy_injective`, `Models.xy_surj`: `xy` is a bijection from the
  points of the curve to the written pairs that pass the curve check.
* `Models.xy_neg`, `Models.xy_double`, `Models.xy_add`, `Models.xy_smul`: the four operations.
* `exists_injective_point`: the finite points inject into pairs of an `x` and a sign.

## Proof strategy

Each formula of the model is rewritten into `val` of a field expression and its cases are matched
with those of mathlib's `Point.add`. In the two cases with a slope it is enough that the slopes
agree (`xy_line`). The scalar multiplication is a loop: after `k` steps its state is
`((n mod 2^k) • P, 2^k • P)`.

## Assumptions

`2`, `3` and `b` are not zero in `K` (fields of `Models`). Then the discriminant `-432 b²` is not
zero, so every solution of the equation is a point, and `(0, 0)` is not a solution.

## References

* EIP-2537, "Curve parameters" and the convention for the point of infinity.
* J. Silverman, *The Arithmetic of Elliptic Curves*, III.2.3 (the group law algorithm).
-/

set_option autoImplicit false
namespace Midfall.Witness
open Midfall.Yul WeierstrassCurve.Affine

variable {α K : Type} [Field K] {F : FieldOps α} {val : K → α} {b : K}

/-- The record `F` computes in the field `K`, an element `x` being written `val x`, and its curve
coefficient is `b`. The first three fields are what makes `Y² = X³ + b` an elliptic curve. -/
structure Models [DecidableEq K] (F : FieldOps α) (val : K → α) (b : K) : Prop where
  two_ne : (2 : K) ≠ 0
  three_ne : (3 : K) ≠ 0
  b_ne : b ≠ 0
  zero : F.zero = val 0
  one : F.one = val 1
  add (x y : K) : F.add (val x) (val y) = val (x + y)
  sub (x y : K) : F.sub (val x) (val y) = val (x - y)
  mul (x y : K) : F.mul (val x) (val y) = val (x * y)
  neg (x : K) : F.neg (val x) = val (-x)
  inv (x : K) : F.inv (val x) = if x = 0 then none else some (val x⁻¹)
  beq (x y : K) : F.beq (val x) (val y) = decide (x = y)
  coeff : F.b = val b

/-- The coordinates of a point as the model writes them: `(0, 0)` stands for infinity. -/
def xy (val : K → α) : (curve b).Point → AffinePt α
  | .zero => (val 0, val 0)
  | .some x y _ => (val x, val y)

/-- The equation of the curve is `y² = x³ + b`. Proof: the other coefficients are zero. -/
theorem curve_equation (x y : K) : (curve b).Equation x y ↔ y ^ 2 = x ^ 3 + b := by
  simp [equation_iff, curve]

/-- The opposite of `(x, y)` has ordinate `-y`. Proof: the other coefficients are zero. -/
theorem curve_negY (x y : K) : (curve b).negY x y = -y := by
  simp [negY, curve]

/-- Infinity is written `(0, 0)`. Proof: by definition. -/
theorem xy_zero : xy val (0 : (curve b).Point) = (val 0, val 0) := rfl

/-- A finite point is written coordinate by coordinate. Proof: by definition. -/
theorem xy_some {x y : K} (h : (curve b).Nonsingular x y) :
    xy val (.some x y h) = (val x, val y) := rfl

/-- The sum of two points on a line of slope `l`, in the form the model computes it. Proof: unfold
mathlib's `addX` and `addY`, whose other coefficients are zero. -/
theorem xy_line {x₁ x₂ y₁ s l : K}
    (h : (curve b).Nonsingular ((curve b).addX x₁ x₂ s) ((curve b).addY x₁ x₂ y₁ s)) (e : s = l) :
    xy val (.some _ _ h) =
      (val (l * l - x₁ - x₂), val (l * (x₁ - (l * l - x₁ - x₂)) - y₁)) := by
  subst e
  rw [xy_some]
  congr 2 <;> simp only [addX, addY, negAddY, negY, curve] <;> ring

namespace Models
variable [DecidableEq K]

/-- Two elements written the same way are equal. Proof: the equality test sees no difference. -/
theorem val_injective (M : Models F val b) : Function.Injective val := fun x y h => by
  have h1 := M.beq x y
  rw [h, M.beq y y] at h1
  simpa using h1.symm

/-- Every solution of the equation is a point, that is, no solution is singular. Proof: the
discriminant is `-432 b²`, and `432 = 2⁴ 3³`. -/
theorem nonsingular (M : Models F val b) {x y : K} (h : y ^ 2 = x ^ 3 + b) :
    (curve b).Nonsingular x y := by
  refine ((curve b).equation_iff_nonsingular_of_Δ_ne_zero ?_).1 ((curve_equation x y).2 h)
  have hΔ : (curve b).Δ = -(2 ^ 4 * 3 ^ 3 * b ^ 2) := by
    simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ M.two_ne)
    (pow_ne_zero _ M.three_ne)) (pow_ne_zero _ M.b_ne))

/-- The model takes `(x, y)` for infinity exactly when both are zero. Proof: its equality test. -/
theorem isInfinity (M : Models F val b) (x y : K) :
    affineIsInfinity F (val x, val y) = decide (x = 0 ∧ y = 0) := by
  simp [affineIsInfinity, M.zero, M.beq]

/-- A finite point is not taken for infinity. Proof: `(0, 0)` would give `b = 0`. -/
theorem isInfinity_some (M : Models F val b) {x y : K} (h : (curve b).Nonsingular x y) :
    affineIsInfinity F (val x, val y) = false := by
  rw [M.isInfinity, decide_eq_false_iff_not]
  rintro ⟨rfl, rfl⟩
  exact M.b_ne (by simpa using ((curve_equation _ _).1 h.1).symm)

/-- `(0, 0)` is taken for infinity. Proof: both coordinates are zero. -/
theorem isInfinity_zero (M : Models F val b) : affineIsInfinity F (val 0, val 0) = true := by
  simp [M.isInfinity]

/-- The curve check of the model is the equation, or infinity. Proof: rewrite each operation. -/
theorem onCurve_iff (M : Models F val b) (x y : K) :
    affineOnCurve F (val x, val y) = true ↔ (x = 0 ∧ y = 0) ∨ y ^ 2 = x ^ 3 + b := by
  simp only [affineOnCurve, M.isInfinity, M.mul, M.add, M.coeff, M.beq, Bool.or_eq_true,
    decide_eq_true_eq, pow_succ, pow_zero, one_mul]

/-- Every point passes the curve check. Proof: it satisfies the equation, or is infinity. -/
theorem xy_onCurve (M : Models F val b) (P : (curve b).Point) :
    affineOnCurve F (xy val P) = true := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (M.onCurve_iff 0 0).2 (.inl ⟨rfl, rfl⟩)
  · exact (M.onCurve_iff x y).2 (.inr ((curve_equation x y).1 h.1))

/-- Different points are written differently. Proof: `val` is injective, and no finite point is
written `(0, 0)`. -/
theorem xy_injective (M : Models F val b) : Function.Injective (xy (b := b) val) := by
  have key {x y : K} (h : (curve b).Nonsingular x y) : (val x, val y) ≠ (val 0, val 0) :=
    fun e => by simpa [e, M.isInfinity_zero] using M.isInfinity_some h
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) e
  · rfl
  · exact (key h' e.symm).elim
  · exact (key h e).elim
  · obtain ⟨hx, hy⟩ := Prod.mk.inj e
    obtain rfl := M.val_injective hx
    obtain rfl := M.val_injective hy
    rfl

/-- Every written pair that passes the curve check is a point. Proof: the check gives the
equation, and no solution is singular. -/
theorem xy_surj (M : Models F val b) (x y : K) (h : affineOnCurve F (val x, val y) = true) :
    ∃ Q : (curve b).Point, xy val Q = (val x, val y) := by
  rcases (M.onCurve_iff x y).1 h with ⟨rfl, rfl⟩ | h
  · exact ⟨.zero, rfl⟩
  · exact ⟨.some x y (M.nonsingular h), rfl⟩

/-- Negation of the model is the opposite. Proof: both keep `x` and negate `y`. -/
theorem xy_neg (M : Models F val b) (P : (curve b).Point) :
    xy val (-P) = affineNeg F (xy val P) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (ite_eq_left M.isInfinity_zero).symm
  · simp only [Point.neg_some, curve_negY, xy, affineNeg, M.isInfinity_some h, Bool.false_eq_true,
      ite_false, M.neg]

/-- Doubling of the model is `P + P`. Proof: a zero ordinate gives infinity on both sides;
otherwise the two tangent slopes agree, since `3x² · (2y)⁻¹ = 3x² / (y + y)`. -/
theorem xy_double (M : Models F val b) (P : (curve b).Point) :
    xy val (P + P) = affineDouble F (xy val P) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Point.zero_def, xy_zero, affineDouble, M.isInfinity_zero, M.zero]
  · simp only [xy_some, affineDouble, M.isInfinity_some h, Bool.false_eq_true, ite_false, M.zero,
      M.one, M.add, M.mul, M.inv, one_add_one_eq_two, two_add_one_eq_three]
    by_cases hy : y = 0
    · rw [Point.add_self_of_Y_eq (by rw [curve_negY, hy, neg_zero]), hy, mul_zero, ite_eq_left rfl]
      rfl
    · have h2 : 2 * y ≠ 0 := mul_ne_zero M.two_ne hy
      have hn : y ≠ (curve b).negY x y := by
        rw [curve_negY]; exact fun e => h2 (by linear_combination e)
      rw [Point.add_self_of_Y_ne hn, ite_eq_right h2, xy_line (l := 3 * (x * x) * (2 * y)⁻¹)]
      · simp only [M.mul, M.sub, sub_sub, ← two_mul]
      · rw [slope_of_Y_ne rfl hn, curve_negY, div_eq_mul_inv]
        simp only [curve]
        congr 2 <;> ring

/-- Addition of the model is the sum of the group. Proof: the cases are the same (infinity, equal
abscissas, the rest); two points with one abscissa are equal or opposite, and otherwise the two
chord slopes agree. -/
theorem xy_add (M : Models F val b) (P Q : (curve b).Point) :
    xy val (P + Q) = affineAdd F (xy val P) (xy val Q) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rw [← Point.zero_def, zero_add]
    exact (ite_eq_left M.isInfinity_zero).symm
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rw [← Point.zero_def, add_zero]
    exact ((ite_eq_right (by simp [xy, M.isInfinity_some h₁])).trans
      (ite_eq_left M.isInfinity_zero)).symm
  simp only [xy_some, affineAdd, M.isInfinity_some h₁, M.isInfinity_some h₂, Bool.false_eq_true,
    ite_false, M.zero, M.inv, M.sub, M.beq, decide_eq_true_eq]
  by_cases hx : x₁ = x₂
  · subst hx
    rw [ite_eq_left rfl]
    by_cases hy : y₁ = y₂
    · subst hy
      rw [ite_eq_left rfl, M.xy_double, xy_some]
    · rw [ite_eq_right hy, Point.add_of_Y_eq rfl ((Y_eq_of_X_eq h₁.1 h₂.1 rfl).resolve_left hy)]
      rfl
  · rw [ite_eq_right hx, ite_eq_right (sub_ne_zero.2 (Ne.symm hx)), Point.add_of_X_ne hx,
      xy_line (l := (y₂ - y₁) * (x₂ - x₁)⁻¹)]
    · simp only [M.mul, M.sub]
    · rw [slope_of_X_ne hx, ← neg_sub y₂, ← neg_sub x₂, neg_div_neg_eq, div_eq_mul_inv]

/-- Scalar multiplication of the model is `n • P`. Proof: after `k` steps the state of the loop is
`((n mod 2^k) • P, 2^k • P)`, by induction on `k`, and `n < 2^(log₂ n + 1)`. -/
theorem xy_smul (M : Models F val b) (n : ℕ) (P : (curve b).Point) :
    xy val (n • P) = affineSmul F n (xy val P) := by
  have inv (k : ℕ) : (List.range k).foldl
      (fun (st : AffinePt α × AffinePt α) (i : ℕ) =>
        (if Nat.testBit n i then affineAdd F st.1 st.2 else st.1, affineDouble F st.2))
      ((F.zero, F.zero), xy val P) = (xy val ((n % 2 ^ k) • P), xy val (2 ^ k • P)) := by
    induction k with
    | zero => simp [Nat.mod_one, M.zero, xy_zero]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, ← M.xy_add,
        ← M.xy_double, ← add_smul, ← add_smul, ← two_mul, ← pow_succ', Nat.mod_pow_succ,
        ← Nat.toNat_testBit]
      cases n.testBit k <;> simp
  rw [affineSmul, inv, Nat.mod_eq_of_lt Nat.lt_log2_self]

end Models

/-- The points inject into infinity plus pairs of an abscissa and a sign: at most two points lie
above each `x`. Proof: choose a square root `s` of `x³ + b` for each `x`; the ordinate is `s` or
`-s`, and the sign says which. -/
theorem exists_injective_point (b : K) :
    ∃ f : (curve b).Point → Option (K × Bool), Function.Injective f := by
  classical
  let s (x : K) : K := if h : ∃ y, y ^ 2 = x ^ 3 + b then h.choose else 0
  have hs {x y : K} (h : (curve b).Nonsingular x y) : y = s x ∨ y = -s x := by
    have h1 := (curve_equation x y).1 h.1
    have h2 : ∃ y, y ^ 2 = x ^ 3 + b := ⟨y, h1⟩
    have h3 : s x ^ 2 = x ^ 3 + b := by simp only [s, dite_eq_left h2]; exact h2.choose_spec
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans h3.symm)
  refine ⟨fun | .zero => none | .some x y _ => some (x, decide (y = s x)), ?_⟩
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) e
  · rfl
  · cases e
  · cases e
  · simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_decide] at e
    obtain ⟨rfl, e⟩ := e
    have : y = y' := by
      rcases hs h with h1 | h1 <;> rcases hs h' with h2 | h2 <;> grind
    subst this
    rfl

end Midfall.Witness
