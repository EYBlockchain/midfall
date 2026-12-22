import Midfall.Reference.Common.Curve

/-!
# Midfall.Reference.Theory.Lemmas: exponent identities for the algebra stage

## Purpose
Small algebraic facts that relate the contract's checks to the Rust verifier's, kept for the
algebra theorem (docs/SPEC.md §10). Layer: Reference (theory). Nothing imports this file yet
except the root `Midfall.lean`; it is not on the path to the statements.

Everything is stated over a general field or commutative ring rather than over a pairing. The
content is in the exponents and the indices, so the generality costs nothing, and the lemmas
lift to any `AdmissiblePairing` by bilinearity.

## Main definitions
* `rustEq`, `contractEq`: the exponent forms of the Rust pairing check and of the contract's.

## Main statements
* `pairing_reorder`: the two exponent equations are equivalent; `rustEq_iff`, `contractEq_iff`:
  each says `xR = s * xL`.
* `dualMsm_scale_check`, `contractEq_scale`: scaling both channels by a non-zero factor does not
  change either check (and with the factor 0 it would; the `example`s show it).
* `zH_vanishes`: `Z_H(x) = x^n - 1` vanishes on the powers of an `n`-th root of unity.
* `rotate_omega_eq`: `ω^(i + rot) = ω^i · ω^rot` (the unreduced-index form).

## Proof strategy
Each proof turns the equations into `a = b` with `sub_eq_zero` and closes with `ring`, or
cancels a non-zero factor with `mul_left_cancel₀`. The `example`s at the end evaluate both
sides at small fields, so that no lemma holds for a degenerate reason.

## Assumptions
None.

## References
docs/SPEC.md §10. Rust: `proofs/src/poly/kzg/msm.rs:284-308` (`DualMSM::check`, the order
`e(left, sG2) · e(right, -G2)`). Template:
`proofs/solidity-verifier/templates/partials/verifier/AssemblyHelpers.yul:213-225`
(`ec_pairing`) and `FinalPairing.yul:65-79` (the operands passed swapped).
-/
namespace Midfall.Halo2.Spec.Lemmas

/-! ## The DualMSM pairing-reorder lemma

The Rust verifier checks   e(left, sG2) * e(right, -G2) = 1
The contract checks        e(right, G2) * e(left, -sG2) = 1

The equivalence is needed because the contract's `ec_pairing` (AssemblyHelpers.yul:213-225) lays the
pairing input out as [arg0|G2|arg1|NEG_S_G2] and FinalPairing.yul passes the right point first: a
reordering and a move of the negation between the two pairs. Writing left = xL*g1, right = xR*g1 and
sG2 = s*g2, bilinearity turns each product of pairings into one scalar equation, so the content is
entirely in those exponents and needs no pairing to prove. -/

/-- The Rust-side exponent equation. -/
def rustEq {R : Type*} [CommRing R] (xL xR s : R) : Prop := xL * s - xR = 0

/-- The contract-side exponent equation. -/
def contractEq {R : Type*} [CommRing R] (xL xR s : R) : Prop := xR - s * xL = 0

/-- The Rust-side and the contract-side exponent equations are equivalent: both say `xR = s *
    xL`. -/
theorem pairing_reorder {R : Type*} [CommRing R] (xL xR s : R) :
    rustEq xL xR s ↔ contractEq xL xR s := by
  -- Each direction turns the hypothesis into an equation with `sub_eq_zero`, substitutes it into
  -- the goal (also put in the form `a = b` by `sub_eq_zero`), and closes the commuted product with
  -- `ring`.
  constructor
  · intro h
    rw [rustEq, sub_eq_zero] at h
    rw [contractEq, sub_eq_zero]
    rw [← h]
    ring
  · intro h
    rw [contractEq, sub_eq_zero] at h
    rw [rustEq, sub_eq_zero]
    rw [h]
    ring

/-- Content, so the equivalence above cannot be satisfied by two unsatisfiable
    predicates: each side is equivalent to the single relation the DualMSM is meant to
    enforce. -/
theorem rustEq_iff {R : Type*} [CommRing R] (xL xR s : R) :
    rustEq xL xR s ↔ xR = s * xL := by
  rw [rustEq, sub_eq_zero, eq_comm, mul_comm]

/-- The contract-side equation says `xR = s * xL`. -/
theorem contractEq_iff {R : Type*} [CommRing R] (xL xR s : R) :
    contractEq xL xR s ↔ xR = s * xL := by
  rw [contractEq, sub_eq_zero]

/-! ## Z_H and rotate_omega

The port's Domain carries omega, omega_inv and extended_omega; these are the
identities the per-partial proofs need from them.
-/

/-- **Z_H vanishes on H.** With Z_H(x) = x^n - 1 and ω an n-th root of unity,
    Z_H(ω^i) = 0 for every i. -/
theorem zH_vanishes {F : Type*} [Field F] (ω : F) (n i : ℕ) (h : ω ^ n = 1) :
    (ω ^ i) ^ n = 1 := by
  calc (ω ^ i) ^ n = ω ^ (i * n) := (pow_mul ω i n).symm
    _ = ω ^ (n * i) := by rw [Nat.mul_comm]
    _ = (ω ^ n) ^ i := pow_mul ω n i
    _ = 1 := by rw [h]; exact one_pow _

/-- **rotate_omega agrees with multiplication by ω^rot.** Rotating a domain index
    is multiplying by the rotation factor; the permutation and lookup telescoping
    proofs invoke this repeatedly.

    This is the unreduced-index form. The reduced version
    ω^((i+rot) % n) = ω^i * ω^rot needs only ω^n = 1 and the exponent reduction
    a^(m % n) = a^m; it is `rotate_omega_mod_form` in `Spec/Assumptions/TwoAdicity.lean`. -/
theorem rotate_omega_eq {F : Type*} [Field F] (ω : F) (i rot : ℕ) :
    ω ^ (i + rot) = ω ^ i * ω ^ rot := pow_add ω i rot

/-! ## DualMSM scaling

multi_prepare scales both channels of the DualMSM by a challenge before the final
check, so the check must be invariant under that scaling or the verifier would
reject honest proofs. In exponents, scaling both channels by c scales the whole
equation by c, which preserves zero exactly when c is nonzero.
-/

/-- **The scaling lemma.** With a non-zero factor the check is invariant. The
    non-zero side condition is needed: with c = 0 the scaled equation
    (c*xL)*s - (c*xR) = 0 holds for every xL xR s, so an unscaled check
    can fail while the scaled one passes; the example below is the counterexample.
    The hypothesis is what the challenge squeeze must guarantee.
-/
theorem dualMsm_scale_check {R : Type*} [Field R] (xL xR s c : R) (hc : c ≠ 0) :
    rustEq (c * xL) (c * xR) s ↔ rustEq xL xR s := by
  -- The scaled difference is `c` times the unscaled one (`key`, by `ring`). Forward: cancel the
  -- non-zero `c` (`mul_left_cancel₀`). Backward: the scaled difference is `c * 0 = 0`.
  have key : c * (xL * s - xR) = (c * xL) * s - (c * xR) := by ring
  constructor
  · intro h
    unfold rustEq at h ⊢
    apply mul_left_cancel₀ hc
    rw [mul_zero, key]
    exact h
  · intro h
    unfold rustEq at h ⊢
    rw [← key, h, mul_zero]

/-- The same invariance on the contract side, so scaling and the reorder lemma
    compose without re-deriving anything. -/
theorem contractEq_scale {R : Type*} [Field R] (xL xR s c : R) (hc : c ≠ 0) :
    contractEq (c * xL) (c * xR) s ↔ contractEq xL xR s := by
  -- As for `dualMsm_scale_check`: the scaled difference is `c` times the unscaled one (`key`, by
  -- `ring`); forward cancels the non-zero `c`, backward multiplies `0` by `c`.
  have key : c * (xR - s * xL) = c * xR - s * (c * xL) := by ring
  constructor
  · intro h
    unfold contractEq at h ⊢
    apply mul_left_cancel₀ hc
    rw [mul_zero, key]
    exact h
  · intro h
    unfold contractEq at h ⊢
    rw [← key, h, mul_zero]

/-- The counterexample that makes hc necessary: unscaled check fails, scaled by
    zero it passes. Without this the two lemmas above could hold for a degenerate
    reason and look fine. -/
example : ¬ rustEq (R := ZMod 17) 1 2 1 := by unfold rustEq; decide
example : rustEq (R := ZMod 17) (0 * 1) (0 * 2) 1 := by unfold rustEq; decide
/-- Non-vacuity: the reorder relation holds for some triples and fails for others,
    over a concrete field. Without this the two sides could both be constants. -/
example : rustEq (R := ZMod 17) 1 1 1 := by unfold rustEq; decide
example : ¬ rustEq (R := ZMod 17) 1 2 1 := by unfold rustEq; decide
example : contractEq (R := ZMod 17) 1 1 1 := by unfold contractEq; decide
example : ¬ contractEq (R := ZMod 17) 1 2 1 := by unfold contractEq; decide
example : (2 : ZMod 7) ^ 3 = 1 := by decide
example : ((2 : ZMod 7) ^ 2) ^ 3 = 1 := by decide
example : (2 : ZMod 7) ^ (2 + 2) = (2 : ZMod 7) ^ 2 * (2 : ZMod 7) ^ 2 := by decide

end Midfall.Halo2.Spec.Lemmas
