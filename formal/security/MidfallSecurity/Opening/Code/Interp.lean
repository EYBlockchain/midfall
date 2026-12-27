import MidfallSecurity.Opening.Code.Base
import Midfall.Proofs.Algebra.Field.Interpolation

/-!
# Opening.Code.Interp: code lemma 3, the Reference's interpolation at a general prime

* What this file is: chapter E §5, code lemma 3, in the soundness direction: when
  `lagrangeInterpolate` and then `evalPolynomial` succeed, the points are distinct, there are as
  many values as points, and the value is that of Mathlib's `Lagrange.interpolate`. The main
  package's `Proofs/Algebra/Field/Interpolation.lean` (`interp_eval`, over any field) is the
  completeness direction; this file reads it backwards.
* Where it sits: imports `Opening/Code/Base` and `Field/Interpolation`; used by code lemma 4.
* Main declarations: `lagrangeInterpolate_sound`; the helper `interp_array_eq_range`.
* Status (2026-12-27, wave 2): proved (no `sorry`).
* What it does not do: anything about `fEval` (code lemma 4).
-/

set_option autoImplicit false

namespace Midfall.Security.Opening

open Polynomial Midfall Midfall.Halo2 Midfall.Reference

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- An array is the map of its entries over the range of its indices: the shape in which
    `interp_eval` (`Proofs/Algebra/Field/Interpolation.lean`) takes its points and values. -/
theorem interp_array_eq_range (a : Array (Fr p)) :
    ((List.range a.size).map fun k => a.getD k 0).toArray = a := by
  -- Compare entry by entry: entry `i < a.size` of the map is `a.getD i 0 = a[i]`.
  apply Array.ext (by simp)
  intro i h1 h2
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2]

/-- **Code lemma 3 (interpolation).**

    * In words: if `lagrangeInterpolate points evals` returns `coeffs` and evaluating `coeffs` at
      `x` returns `y`, then the points are distinct, `points` and `evals` have one size, and `y`
      is the value at `x` of the Lagrange interpolant (`interpAt points evals x`).
    * Hypotheses: `h`, `hy`, the two runs.
    * Does not say: anything for runs that fail.
    * Proof: the size and repetition tests (`dup_iff`); no point: both values are `0`; otherwise
      `interp_eval` on the points as a list over `range n`, and determinism. -/
theorem lagrangeInterpolate_sound (points evals coeffs : Array (Fr p)) (x y : Fr p)
    (h : lagrangeInterpolate points evals = .ok coeffs)
    (hy : evalPolynomial numThreads coeffs x = .ok y) :
    points.toList.Nodup ∧ points.size = evals.size ∧ y = interpAt points evals x := by
  -- Strategy: the two tests at the head of `lagrangeInterpolate` (`:173` the sizes, `:177` the
  -- repetition, read with `dup_iff`) must pass, or `h` would be an error. Then write both arrays
  -- as maps over `range n` (`interp_array_eq_range`): with no point the result is `#[]`, whose
  -- value is `0`, as is the interpolant on the empty set; with `n > 0` points `interp_eval` gives
  -- some coefficients and their value, and `h`, `hy` pin them down (the runs are functions).
  have hsz : points.size = evals.size := by
    by_contra hne
    simp [lagrangeInterpolate, hne, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  have hnd : points.toList.Nodup := by
    by_contra hd
    have hdup := (Proofs.Algebra.dup_iff points.toList).mpr hd
    simp only [lagrangeInterpolate, hdup] at h
    simp [hsz, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  refine ⟨hnd, hsz, ?_⟩
  have hp := interp_array_eq_range points
  have he := interp_array_eq_range evals
  rw [← hsz] at he
  rcases Nat.eq_zero_or_pos points.size with h0 | hn
  · -- No point: the result is the empty coefficient list, of value `0`.
    have hp0 : points = #[] := Array.eq_empty_of_size_eq_zero h0
    have he0 : evals = #[] := Array.eq_empty_of_size_eq_zero (hsz ▸ h0)
    subst hp0 he0
    have hc : coeffs = #[] := by
      simp [lagrangeInterpolate, lagrangeGo, batchInvert, lagrangeReshape] at h
      exact h
    subst hc
    have hy0 : y = 0 := by
      simp [numThreads, evalPolynomial, evaluate, pure, Except.pure] at hy
      exact hy.symm
    simp [hy0, interpAt]
  · -- `n > 0` points: `interp_eval` on the arrays written as maps over `range n`.
    obtain ⟨c, hc, hcv⟩ := Proofs.Algebra.interp_eval points.size hn
      (fun k => points.getD k 0) (fun k => evals.getD k 0) x
      (by have hl := congrArg Array.toList hp; rw [List.toList_toArray] at hl; rw [hl]; exact hnd)
    rw [hp, he, h] at hc
    cases hc
    rw [show numThreads = 1 from rfl, hcv] at hy
    cases hy
    rfl

end Midfall.Security.Opening
