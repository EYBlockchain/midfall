import MidfallSecurity.Opening.Local
import Mathlib.LinearAlgebra.Lagrange

/-!
# Opening.Pairing: the final pairing equation and the dichotomy at `τ`

* What this file is: the meaning of `DualMSM.check` under `SrsOf` (an equation in `G₁`), the
  guard predicate `GuardHolds` (also consumed by layer H), the linearity of `commit`, and the
  dichotomy "the residual polynomial is zero, or `τ` is a root of a non-zero polynomial".
* Where it sits: imports `Opening/Local`; used by `Opening/Rounds`.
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

/-- **Guard semantics.** In words: with the parameters of the secret `τ`, the final pairing check
    passes exactly when `τ · left = right`. Hypotheses: `hsrs` (with arbitrary `params` the check
    means nothing). Does not say: anything for other parameters. Proof: unfold `DualMSM.check`,
    `decideBool`; bilinearity gives `e(τ·L - R, g₂) = 0`; `e(·, g₂)` is injective on `G₁` because
    `G₁` has prime order and `e(g₁, g₂) ≠ 0` (`P.hNonDeg`). -/
theorem check_iff (τ : Fr p) (params : ParamsVerifierKZG G₁ G₂) (hsrs : SrsOf (P := P) τ params)
    (g : DualMSM (Fr p) G₁ G₂ Gₜ) :
    DualMSM.check g params = true ↔ GuardHolds τ g := by
  -- Strategy: `Midfall.Reference.dualMSM_check_iff` + `rustPairingCheck_iff_spec` (hn from
  -- `ofParams`), then `e(L, τ g₂) = e(τ L, g₂)` (`LinearMap.map_smul`), and injectivity of
  -- `X ↦ e(X, g₂)`: kernel is a subgroup of a prime-order group not containing `g₁`.
  sorry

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
  -- Strategy: `smul_left_injective` for a torsion-free-by-prime-order module, using `P.hG₁`.
  sorry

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
  -- case on `X * Lp - Rp = 0`; degree by `natDegree_sub_le`, `natDegree_X_mul_le`.
  sorry

end Midfall.Security.Opening
