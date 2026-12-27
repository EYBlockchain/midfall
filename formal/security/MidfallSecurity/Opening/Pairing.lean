import MidfallSecurity.Opening.Local
import Mathlib.LinearAlgebra.Lagrange

/-!
# Opening.Pairing: the final pairing equation and the dichotomy at `τ`

* What this file is: the meaning of `DualMSM.check` under `SrsOf` (an equation in `G₁`), the
  guard predicate `GuardHolds` (also consumed by layer H), the linearity of `commit`, and the
  dichotomy "the residual polynomial is zero, or `τ` is a root of a non-zero polynomial".
* Where it sits: imports `Opening/Local` (and through it Core's `commit`, `SrsOf`); used by
  `Opening/Rounds`.
* What it does not do: probability, hardness; the root game is layer G's.
-/

set_option autoImplicit false

namespace Midfall.Security.Opening

open Polynomial Midfall Midfall.Halo2

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The deferred claim of a guard**: `τ · left = right` in `G₁` (R/05 §6, SPEC §6.1). -/
def GuardHolds (τ : Fr p) (g : DualMSM (Fr p) G₁ G₂ Gₜ) : Prop :=
  gsmul τ g.left.eval = g.right.eval

/-- A `Decidable` witness read as a `Bool` is `true` exactly when the equation holds. -/
theorem decideBool_eq_true_iff {α : Type} {a b : α} (d : Decidable (a = b)) :
    decideBool d = true ↔ a = b := by
  -- Two cases of the witness.
  cases d <;> simp [decideBool, *]

/-- **`e(·, g₂)` is injective on `G₁`.**

    * In words: the only point of `G₁` whose pairing with the generator `g₂` is the identity of
      `Gₜ` is the identity of `G₁`.
    * Hypotheses: none beyond the pairing class: `G₁` has prime order and `e(g₁, g₂) ≠ 1`.
    * Does not say: anything about pairings with other points of `G₂`.
    * Proof: a point `X ≠ 1` of a group of prime order generates it, so `g₁ = X ^ k` for an
      integer `k`; then `e(g₁, g₂) = k · e(X, g₂) = 0`, against `P.hNonDeg`. -/
theorem pair_g₂_eq_zero (X : Additive G₁) (h : P.e X (Additive.ofMul P.g₂) = 0) : X = 0 := by
  -- By contradiction: `X` generates `G₁`, so `g₁` is an integer multiple of it.
  by_contra hX
  have hX1 : Additive.toMul X ≠ 1 := fun h1 => hX (by rw [← ofMul_toMul X, h1, ofMul_one])
  have htop := zpowers_eq_top_of_prime_card (PrimeOrderWith.hCard (G := G₁)) hX1
  have hmem : P.g₁ ∈ Subgroup.zpowers (Additive.toMul X) := by rw [htop]; exact Subgroup.mem_top _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmem
  apply P.hNonDeg
  have hg : Additive.ofMul P.g₁ = k • X := by rw [← hk, ofMul_zpow, ofMul_toMul]
  rw [hg, ← LinearMap.flip_apply, map_zsmul, LinearMap.flip_apply, h, smul_zero]

/-- **Guard semantics.** In words: with the parameters of the secret `τ`, the final pairing check
    passes exactly when `τ · left = right`. Hypotheses: `hsrs` (with arbitrary `params` the check
    means nothing). Does not say: anything for other parameters. Proof: unfold `DualMSM.check`,
    `decideBool`; bilinearity gives `e(τ·L - R, g₂) = 0`; `e(·, g₂)` is injective on `G₁` because
    `G₁` has prime order and `e(g₁, g₂) ≠ 0` (`P.hNonDeg`). -/
theorem check_iff (τ : Fr p) (params : ParamsVerifierKZG G₁ G₂) (hsrs : SrsOf (P := P) τ params)
    (g : DualMSM (Fr p) G₁ G₂ Gₜ) :
    DualMSM.check g params = true ↔ GuardHolds τ g := by
  -- Strategy: unfold `check` and `SrsOf`; the equation is `e(L, τ·g₂) + e(R, g₂⁻¹) = 0`, which by
  -- bilinearity is `e(τ·L − R, g₂) = 0`; `pair_g₂_eq_zero` (injectivity) gives `τ·L = R`.
  subst hsrs
  unfold DualMSM.check GuardHolds
  rw [decideBool_eq_true_iff, toMul_eq_one]
  simp only [ParamsVerifierKZG.ofParams]
  set L := g.left.eval
  set R := g.right.eval
  -- The two pairing terms as one: `e(τ·L − R, g₂)`.
  have hsum : P.e (Additive.ofMul L) (Additive.ofMul (gsmul τ P.g₂)) +
      P.e (Additive.ofMul R) (Additive.ofMul P.g₂⁻¹) =
      P.e (τ • Additive.ofMul L - Additive.ofMul R) (Additive.ofMul P.g₂) := by
    show P.e (Additive.ofMul L) (τ • Additive.ofMul P.g₂) +
      P.e (Additive.ofMul R) (Additive.ofMul P.g₂⁻¹) = _
    rw [ofMul_inv, map_neg, map_smul, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, sub_eq_add_neg]
  rw [hsum]
  constructor
  · intro h
    have h0 := pair_g₂_eq_zero (P := P) _ h
    rw [sub_eq_zero] at h0
    exact congrArg Additive.toMul h0
  · intro h
    have h' : τ • Additive.ofMul L = Additive.ofMul R := congrArg Additive.ofMul h
    rw [h', sub_self, map_zero, LinearMap.zero_apply]

/-- `commit` is additive. -/
theorem commit_add (τ : Fr p) (f g : (Fr p)[X]) :
    commit (P := P) τ (f + g) = commit (P := P) τ f * commit (P := P) τ g := by
  -- `eval_add` then `gsmul_add`.
  unfold commit
  rw [eval_add, gsmul_add]

/-- `commit` is homogeneous. -/
theorem commit_C_mul (τ a : Fr p) (f : (Fr p)[X]) :
    commit (P := P) τ (C a * f) = gsmul a (commit (P := P) τ f) := by
  -- `eval_mul`, `eval_C`, then `gsmul_mul_gsmul`.
  unfold commit
  rw [eval_mul, eval_C, gsmul_mul_gsmul]

/-- `commit` is injective in the value at `τ`. Proof: `g₁ ≠ 1` in a group of prime order, so
    `a ↦ a·g₁` is injective. -/
theorem commit_eq_iff (τ : Fr p) (f g : (Fr p)[X]) :
    commit (P := P) τ f = commit (P := P) τ g ↔ f.eval τ = g.eval τ := by
  -- Strategy: `a ↦ a • g₁` is injective on the `ZMod p`-module `Additive G₁` (a vector space
  -- over a field, `smul_left_injective`) because `g₁ ≠ 1` (`P.hG₁`).
  unfold commit gsmul
  constructor
  · intro h
    have h' : (f.eval τ) • Additive.ofMul P.g₁ = (g.eval τ) • Additive.ofMul P.g₁ :=
      congrArg Additive.ofMul h
    have hg₁ : Additive.ofMul P.g₁ ≠ 0 := fun h0 => P.hG₁ (by simpa using h0)
    exact smul_left_injective (ZMod p) hg₁ h'
  · intro h
    rw [h]

/-- **The dichotomy at `τ`.** In words: if the guard of an opening holds and its two sides are the
    commitments of `Lp`, `Rp`, then the polynomial `X·Lp − Rp` is zero, or it is a non-zero
    polynomial of degree at most `N` that vanishes at `τ`. Hypotheses: `hL`, `hR` (the algebraic
    model's coefficients for the two sides); `hdeg` (degrees below `N`). Does not say: that the
    second case is unlikely (that is the root game, layer G). Proof: `commit_eq_iff`. -/
theorem residual_dichotomy (τ : Fr p) (N : ℕ) (g : DualMSM (Fr p) G₁ G₂ Gₜ) (Lp Rp : (Fr p)[X])
    (hL : g.left.eval = commit (P := P) τ Lp) (hR : g.right.eval = commit (P := P) τ Rp)
    (hdegL : Lp.natDegree < N) (hdegR : Rp.natDegree ≤ N) (hg : GuardHolds τ g) :
    X * Lp - Rp = 0 ∨
      (X * Lp - Rp ≠ 0 ∧ (X * Lp - Rp).eval τ = 0 ∧ (X * Lp - Rp).natDegree ≤ N) := by
  -- Strategy: `hg` with `hL`, `hR`, `commit_C_mul` and `commit_eq_iff` gives `τ·Lp(τ) = Rp(τ)`;
  -- case on `X * Lp - Rp = 0`; degree by `natDegree_sub_le`, `natDegree_mul_le`.
  have hcom : commit (P := P) τ (C τ * Lp) = commit (P := P) τ Rp := by
    rw [commit_C_mul, ← hL, ← hR]
    exact hg
  have hroot : (X * Lp - Rp).eval τ = 0 := by
    rw [commit_eq_iff, eval_mul, eval_C] at hcom
    rw [eval_sub, eval_mul, eval_X, hcom, sub_self]
  by_cases h0 : X * Lp - Rp = 0
  · exact Or.inl h0
  · refine Or.inr ⟨h0, hroot, ?_⟩
    -- `deg (X·Lp) ≤ 1 + deg Lp ≤ N` and `deg Rp ≤ N`.
    refine (natDegree_sub_le _ _).trans (max_le ?_ hdegR)
    refine natDegree_mul_le.trans ?_
    have := natDegree_X_le (R := Fr p)
    omega

end Midfall.Security.Opening
