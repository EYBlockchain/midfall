import Midfall.Reference.Exec.Kzg.Msm

/-!
# Midfall.Reference.Exec.Kzg.GSMul: algebraic laws of the scalar action `gsmul`

## Purpose
`gsmul` (`Exec/Kzg/Msm.lean`) multiplies a group element by a scalar. The port writes the
groups multiplicatively, as the Rust does, while the scalar action is the
`Module (ZMod p) (Additive G)` instance, so `gsmul s Q = Additive.toMul (s • Additive.ofMul Q)`.
This file proves the laws of `gsmul` once, so that a proof that folds a multi-scalar
multiplication over `gsmul` cites them instead of unfolding the `Additive` transport. Layer:
Reference (docs/SPEC.md §3), proof side; it defines nothing.
`Midfall/Reference/AccumulatorVerdict.lean` uses it.

## Main definitions
None.

## Main statements
* `gsmul_zero`: the zero scalar sends every point to the identity.
* `gsmul_one`: the scalar one fixes every point.
* `gsmul_one_pt`: every scalar fixes the identity.
* `gsmul_mul`: the action distributes over the group operation in the point.
* `gsmul_add`: the action of a sum of scalars is the product of the actions.
* `gsmul_mul_gsmul`: the action of a product of scalars is the composition of the actions.
* `gsmul_nat`: at a natural number scalar `n`, the action is the `n`-th power.

## Proof strategy
Each law except `gsmul_nat` unfolds `gsmul` with `show` and rewrites with one module law
(`zero_smul`, `one_smul`, `smul_zero`, `smul_add`, `add_smul`, `smul_smul`), using Mathlib's
root-namespace transport lemmas `ofMul_one` and `ofMul_mul` where the point changes; the rest is
`rfl`. `gsmul_nat` is an induction on `n` from `gsmul_zero`, `gsmul_add` and `gsmul_one`.

## Assumptions
None beyond the instances of the section: a group `G₁` of prime order `p` with a
`ZMod p`-module structure on its additive form.

## References
docs/SPEC.md §3; docs/port-audit.md, second pass, item 4 (seven theorems, no definition).
Rust: `proofs/src/poly/kzg/msm.rs:163-191` (`msm_specific`, whose zero filter is at `:168`).
-/

namespace Midfall
open Midfall.Halo2

variable {p : ℕ} [Fact (Nat.Prime p)]

section Msm
variable {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]

/-- Zero acts trivially: 0 • Q = 1. This is what makes the zero filter of
    msmSpecific (dropping zero coefficients, msm.rs:168) a semantic no-op; the
    proof of `msmSpecific_eq_prod` in `AccumulatorVerdict.lean` uses it so. -/
theorem gsmul_zero (Q : G₁) : gsmul (p := p) (0 : Fr p) Q = 1 := by
  show Additive.toMul ((0 : ZMod p) • Additive.ofMul Q) = 1
  rw [zero_smul]; rfl

/-- One acts as the identity. -/
theorem gsmul_one (Q : G₁) : gsmul (p := p) (1 : Fr p) Q = Q := by
  show Additive.toMul ((1 : ZMod p) • Additive.ofMul Q) = Q
  rw [one_smul]; rfl

/-- Any scalar fixes the identity: c • 1 = 1. -/
theorem gsmul_one_pt (c : Fr p) : gsmul (p := p) c (1 : G₁) = 1 := by
  show Additive.toMul (c • Additive.ofMul (1 : G₁)) = 1
  rw [ofMul_one, smul_zero]; rfl

/-- The action is additive in the point: c • (x * y) = (c • x) * (c • y). -/
theorem gsmul_mul (a : Fr p) (x y : G₁) :
    gsmul (p := p) a (x * y) = gsmul (p := p) a x * gsmul (p := p) a y := by
  show Additive.toMul (a • Additive.ofMul (x * y)) = _
  rw [ofMul_mul x y, smul_add]; rfl

/-- The action is additive in the scalar: (a + b) • Q = (a • Q) * (b • Q). -/
theorem gsmul_add (a b : Fr p) (Q : G₁) :
    gsmul (p := p) (a + b) Q = gsmul (p := p) a Q * gsmul (p := p) b Q := by
  show Additive.toMul ((a + b) • Additive.ofMul Q) = _
  rw [add_smul]; rfl

/-- The action is multiplicative in the scalar: (a * b) • Q = a • (b • Q). -/
theorem gsmul_mul_gsmul (a b : Fr p) (Q : G₁) :
    gsmul (p := p) (a * b) Q = gsmul (p := p) a (gsmul (p := p) b Q) := by
  show Additive.toMul ((a * b) • Additive.ofMul Q) = _
  rw [← smul_smul]; rfl

/-- The scalar action agrees with the multiplicative power at a natural exponent.
    The one place where the two notations have to be reconciled. -/
theorem gsmul_nat (n : ℕ) (Q : G₁) : gsmul (p := p) (n : Fr p) Q = Q ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, gsmul_zero, pow_zero]
  | succ k ih => rw [Nat.cast_add, Nat.cast_one, gsmul_add, ih, pow_succ, gsmul_one]

end Msm

end Midfall
