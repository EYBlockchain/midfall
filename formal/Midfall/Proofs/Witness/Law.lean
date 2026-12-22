import Midfall.Proofs.Witness.Generic

/-!
# The byte model of the two curve groups computes mathlib's group law

## Purpose

The precompiles of the byte model compute with `affineAdd` and `affineSmul` over pairs of
naturals (`fpOps`) and pairs of pairs (`fp2Ops`). This file proves that, on the written points of
`Y² = X³ + 4` over `Fp` and of `Y² = X³ + 4 (v + 1)` over `Fp2`, they compute the group law of
mathlib, and that the first group is finite with at most `2 p + 1` elements.

## Main definitions

* `val₂`: an element of `Fp2` as the model writes it, a pair of canonical numbers.

## Main statements

* `models₁`, `models₂`: `fpOps` computes in `Fp`, `fp2Ops` computes in `Fp2`.
* `xy₁_canon`, `xy₁_onCurve`, `xy₁_injective`, `xy₁_surj` and the same for `xy₂`: the points of
  the curve are the canonical pairs that pass the curve check, each written once.
* `xy₁_add`, `xy₁_smul`, `xy₂_add`, `xy₂_smul`, `xy₂_neg`: the operations agree.
* `card_E₁`: the first curve has at most `2 p + 1` points.

## Proof strategy

`Generic.lean` proves everything over any field for a record of functions that
satisfies `Models`. Here `models₁` and `models₂` check that the two records do: a reduction modulo
`p` is a cast to `ZMod p`, and there the model's expression is the field operation. The coordinates
`xy₁` and `xy₂` are the generic `xy`, so each theorem is an instance of a generic one.

## Assumptions

None beyond the primality of `p`, which the project proves (`BasePrime.lean`).

## References

* EIP-2537, "Curve parameters": the prime, the two coefficients, and `Fp2 = Fp[v]/(v² + 1)`.
-/

set_option autoImplicit false
namespace Midfall.Witness
open Midfall.Yul Midfall.Assumptions

/-- Equality in `Fp` is decidable. Proof: it is in `ZMod`. -/
noncomputable instance : DecidableEq K₁ := inferInstance

/-! ## The two records of functions compute in the two fields -/

/-- A number reduced modulo `p` is the canonical number of its class. Proof: `ZMod.val_natCast`. -/
theorem mod_eq_val {n : ℕ} {x : K₁} (h : (n : K₁) = x) : n % blsP = x.val := by
  rw [← h, ZMod.val_natCast]

/-- A canonical number is its own remainder. Proof: it is less than `p`. -/
theorem val_mod (x : K₁) : x.val % blsP = x.val := Nat.mod_eq_of_lt x.val_lt

/-- The model's `(n + p - x) mod p` is a subtraction. Proof: cast to `ZMod p`, where `p` is `0`. -/
theorem sub_mod_eq_val (n : ℕ) (x : K₁) : (n + blsP - x.val) % blsP = ((n : K₁) - x).val :=
  mod_eq_val (by simp [Nat.cast_sub (x.val_lt.le.trans (Nat.le_add_left _ n))])

/-- The model's `(p - n mod p) mod p` is the opposite. Proof: cast to `ZMod p`. -/
theorem neg_mod_eq_val (n : ℕ) : (blsP - n % blsP) % blsP = (-(n : K₁)).val :=
  mod_eq_val (by simp [Nat.cast_sub (Nat.mod_lt n (Fact.out : blsP.Prime).pos).le])

/-- `fpInv` is the inverse, and refuses exactly zero. Proof: `fpInv_correct` (Fermat). -/
theorem fpInv_val (x : K₁) : fpInv x.val = if x = 0 then none else some (x⁻¹).val := by
  split_ifs with h
  · rw [h, ZMod.val_zero, fpInv_zero]
  · rw [fpInv_correct _ (Nat.pos_of_ne_zero ((ZMod.val_ne_zero x).2 h)) x.val_lt,
      ZMod.natCast_zmod_val]

/-- The model's equality test on canonical numbers is equality. Proof: `ZMod.val` is injective. -/
theorem beq_val (x y : K₁) : (x.val % blsP == y.val % blsP) = decide (x = y) := by
  rw [val_mod, val_mod, Bool.beq_eq_decide_eq, decide_eq_decide]
  exact (ZMod.val_injective _).eq_iff

/-- The model's zero test on a canonical number is the zero test. Proof: `beq_val` at `0`. -/
theorem beq_zero (x : K₁) : (x.val % blsP == 0) = decide (x = 0) := by
  simpa only [ZMod.val_zero, Nat.zero_mod] using beq_val x 0

/-- A small positive number is not zero in `Fp`. Proof: `p` does not divide it. -/
theorem ofNat_ne_zero {n : ℕ} (h0 : n ≠ 0) (h : n < blsP) : (n : K₁) ≠ 0 := fun e =>
  h0 (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff n blsP).1 e) h)

/-- **`fpOps` computes in `Fp`.** Proof: each function is a cast to `ZMod p`. -/
theorem models₁ : Models fpOps (ZMod.val : K₁ → ℕ) 4 where
  two_ne := ofNat_ne_zero (n := 2) (by decide) (by decide +kernel)
  three_ne := ofNat_ne_zero (n := 3) (by decide) (by decide +kernel)
  b_ne := ofNat_ne_zero (n := 4) (by decide) (by decide +kernel)
  zero := ZMod.val_zero.symm
  one := mod_eq_val Nat.cast_one
  add x y := mod_eq_val (by simp)
  sub x y := by simp only [fpOps, val_mod, sub_mod_eq_val, ZMod.natCast_zmod_val]
  mul x y := mod_eq_val (by simp)
  neg x := by simp only [fpOps, neg_mod_eq_val, ZMod.natCast_zmod_val]
  inv := fpInv_val
  beq := beq_val
  coeff := (Nat.mod_eq_of_lt (by decide +kernel)).symm.trans (mod_eq_val (n := 4) (by norm_num))

/-- An element of `Fp2` as the model writes it: the two canonical numbers. -/
def val₂ (x : K₂) : ℕ × ℕ := (x.re.val, x.im.val)

/-- **`fp2Ops` computes in `Fp2`.** Proof: coordinate by coordinate; the inverse is the conjugate
over the norm `re² + im²`, which is zero only at zero because `-1` is not a square. -/
theorem models₂ : Models fp2Ops val₂ (⟨4, 4⟩ : K₂) where
  two_ne h := models₁.two_ne (congrArg QuadraticAlgebra.re h)
  three_ne h := models₁.three_ne (congrArg QuadraticAlgebra.re h)
  b_ne h := models₁.b_ne (congrArg QuadraticAlgebra.re h)
  zero := Prod.ext models₁.zero models₁.zero
  one := Prod.ext (by decide +kernel) models₁.zero
  add x y := Prod.ext (models₁.add x.re y.re) (models₁.add x.im y.im)
  sub x y := Prod.ext (models₁.sub x.re y.re) (models₁.sub x.im y.im)
  mul x y := Prod.ext (by
    have h := (ZMod.val_lt (x.im * y.im)).le
    rw [ZMod.val_mul] at h
    exact mod_eq_val (by simp [val₂, Nat.cast_sub h])) (mod_eq_val (by simp [val₂]))
  neg x := Prod.ext (models₁.neg x.re) (models₁.neg x.im)
  inv x := by
    have hn : (x.re.val * x.re.val + x.im.val * x.im.val) % blsP = x.norm.val :=
      mod_eq_val (by simp [QuadraticAlgebra.norm_def])
    simp only [fp2Ops, val₂, beq_zero, hn, fpInv_val, QuadraticAlgebra.norm_eq_zero_iff_eq_zero,
      QuadraticAlgebra.ext_iff (y := (0 : K₂)), QuadraticAlgebra.re_zero,
      QuadraticAlgebra.im_zero, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs with h
    · rfl
    · exact congrArg some (Prod.ext (mod_eq_val (by simp [mul_comm]))
        ((neg_mod_eq_val _).trans (by simp [mul_comm])))
  beq x y := by
    simp only [fp2Ops, val₂, beq_val, QuadraticAlgebra.ext_iff, Bool.decide_and]
  coeff := Prod.ext models₁.coeff models₁.coeff

/-! ## The first group -/

/-- `xy₁` is the generic writing of points. Proof: by cases. -/
theorem xy₁_eq : xy₁ = xy (ZMod.val : K₁ → ℕ) := by
  funext P; rcases P with _ | _
  · exact Prod.ext models₁.zero models₁.zero
  · rfl

/-- The coordinates of a point are canonical numbers. Proof: `ZMod.val_lt`. -/
theorem xy₁_canon (P : E₁) : Canon₁ (xy₁ P) := by
  rw [xy₁_eq]
  rcases P with _ | ⟨x, y, _⟩
  exacts [⟨(0 : K₁).val_lt, (0 : K₁).val_lt⟩, ⟨x.val_lt, y.val_lt⟩]

/-- A point passes the curve check. Proof: `Models.xy_onCurve`. -/
theorem xy₁_onCurve (P : E₁) : affineOnCurve fpOps (xy₁ P) = true := by
  rw [xy₁_eq]; exact models₁.xy_onCurve P

/-- Different points are written differently. Proof: `Models.xy_injective`. -/
theorem xy₁_injective : Function.Injective xy₁ := xy₁_eq ▸ models₁.xy_injective

/-- Canonical coordinates that pass the curve check are those of a point. Proof: a canonical
number is the number of its class; then `Models.xy_surj`. -/
theorem xy₁_surj (P : AffinePt Nat) (hc : Canon₁ P) (h : affineOnCurve fpOps P = true) :
    ∃ Q, xy₁ Q = P := by
  have e : P = ((P.1 : K₁).val, (P.2 : K₁).val) :=
    Prod.ext (ZMod.val_cast_of_lt hc.1).symm (ZMod.val_cast_of_lt hc.2).symm
  rw [e, xy₁_eq]; exact models₁.xy_surj _ _ (e ▸ h)

/-- `affineAdd` is the sum of the first group. Proof: `Models.xy_add`. -/
theorem xy₁_add (P Q : E₁) : xy₁ (P + Q) = affineAdd fpOps (xy₁ P) (xy₁ Q) := by
  rw [xy₁_eq]; exact models₁.xy_add P Q

/-- `affineSmul` is the multiple in the first group. Proof: `Models.xy_smul`. -/
theorem xy₁_smul (n : Nat) (P : E₁) : xy₁ (n • P) = affineSmul fpOps n (xy₁ P) := by
  rw [xy₁_eq]; exact models₁.xy_smul n P

/-! ## The second group -/

/-- `xy₂` is the generic writing of points. Proof: by cases. -/
theorem xy₂_eq : xy₂ = xy val₂ := by
  funext P; rcases P with _ | _
  · exact Prod.ext models₂.zero models₂.zero
  · rfl

/-- The coordinates of a point are canonical numbers. Proof: `ZMod.val_lt`. -/
theorem xy₂_canon (P : E₂) : Canon₂ (xy₂ P) := by
  rw [xy₂_eq]
  have k (x : K₂) : (val₂ x).1 < blsP ∧ (val₂ x).2 < blsP := ⟨x.re.val_lt, x.im.val_lt⟩
  rcases P with _ | ⟨x, y, _⟩
  exacts [⟨k 0, k 0⟩, ⟨k x, k y⟩]

/-- A point passes the curve check. Proof: `Models.xy_onCurve`. -/
theorem xy₂_onCurve (P : E₂) : affineOnCurve fp2Ops (xy₂ P) = true := by
  rw [xy₂_eq]; exact models₂.xy_onCurve P

/-- Different points are written differently. Proof: `Models.xy_injective`. -/
theorem xy₂_injective : Function.Injective xy₂ := xy₂_eq ▸ models₂.xy_injective

/-- Canonical coordinates that pass the curve check are those of a point. Proof: a canonical
pair is the pair of its class; then `Models.xy_surj`. -/
theorem xy₂_surj (P : AffinePt (Nat × Nat)) (hc : Canon₂ P)
    (h : affineOnCurve fp2Ops P = true) : ∃ Q, xy₂ Q = P := by
  have k {u : ℕ × ℕ} (hu : u.1 < blsP ∧ u.2 < blsP) : u = val₂ ⟨u.1, u.2⟩ :=
    Prod.ext (ZMod.val_cast_of_lt hu.1).symm (ZMod.val_cast_of_lt hu.2).symm
  have e : P = (val₂ ⟨P.1.1, P.1.2⟩, val₂ ⟨P.2.1, P.2.2⟩) := Prod.ext (k hc.1) (k hc.2)
  rw [e, xy₂_eq]; exact models₂.xy_surj _ _ (e ▸ h)

/-- `affineAdd` is the sum of the second group. Proof: `Models.xy_add`. -/
theorem xy₂_add (P Q : E₂) : xy₂ (P + Q) = affineAdd fp2Ops (xy₂ P) (xy₂ Q) := by
  rw [xy₂_eq]; exact models₂.xy_add P Q

/-- `affineSmul` is the multiple in the second group. Proof: `Models.xy_smul`. -/
theorem xy₂_smul (n : Nat) (P : E₂) : xy₂ (n • P) = affineSmul fp2Ops n (xy₂ P) := by
  rw [xy₂_eq]; exact models₂.xy_smul n P

/-- The opposite of a point has the same `x` and the opposite `y`, also at infinity, where `p`
reduces to `0`. Proof: by cases, each coordinate being an opposite in `Fp`. -/
theorem xy₂_neg (P : E₂) : xy₂ (-P) = ((xy₂ P).1,
    ((blsP - (xy₂ P).2.1) % blsP, (blsP - (xy₂ P).2.2) % blsP)) := by
  have k (x : K₁) : (blsP - x.val) % blsP = (-x).val := by
    rw [← val_mod x, neg_mod_eq_val, ZMod.natCast_zmod_val]
  rw [xy₂_eq]
  rcases P with _ | ⟨x, y, h⟩
  · have k0 := k 0
    rw [neg_zero] at k0
    exact Prod.ext rfl (Prod.ext k0.symm k0.symm)
  · rw [WeierstrassCurve.Affine.Point.neg_some, xy_some, curve_negY]
    exact Prod.ext rfl (Prod.ext (k y.re).symm (k y.im).symm)

/-! ## The first group is finite -/

/-- At most two points above each `x`. Proof: `exists_injective_point` over a finite field. -/
instance : Finite E₁ := (exists_injective_point (4 : K₁)).elim fun _ h => .of_injective _ h

/-- The first curve has at most `2 p + 1` points: infinity, and two for each `x`. Proof: count
the target of `exists_injective_point`. -/
theorem card_E₁ : Nat.card E₁ ≤ 2 * blsP + 1 := by
  obtain ⟨f, h⟩ := exists_injective_point (4 : K₁)
  refine (Nat.card_le_card_of_injective f h).trans (le_of_eq ?_)
  rw [Finite.card_option, Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_bool, mul_comm]

end Midfall.Witness
