import Midfall.Spec.Input
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Midfall.Proofs.Witness.Curves: the two curves of BLS12-381 in mathlib

## Purpose
The byte model of the precompiles (`Midfall/Spec/Externals.lean`) computes with numbers. mathlib has
elliptic curves as groups. This file names the two curves in mathlib and says how the byte model
writes their points.

## Main definitions
* `K₁`, `K₂`: the fields `Fp` and `Fp2`. `curve b`: the curve `Y² = X³ + b`.
* `E₁`, `E₂`: the points of the two curves, with mathlib's group law.
* `xy₁`, `xy₂`: the coordinates of a point as the byte model writes them.
* `Canon₁`, `Canon₂`: coordinates below the modulus.

## Main statements
None but one instance: `-1` is not a square in `Fp`, so `Fp2` is a field.

## Proof strategy
`p = 3 mod 4`, by a computation in the kernel, and mathlib's criterion.

## Assumptions
None.

## References
EIP-2537; `Midfall/Spec/Externals.lean` (`fpOps`, `fp2Ops`).
-/
set_option autoImplicit false
namespace Midfall.Witness
open Midfall.Yul Midfall.Assumptions

/-- `Fp`. -/
abbrev K₁ : Type := ZMod blsP
/-- `-1` is not a square in `Fp`, because `p = 3 mod 4`. -/
instance : Fact (¬ IsSquare (-1 : K₁)) := ⟨by
  rw [ZMod.exists_sq_eq_neg_one_iff]; exact fun h => h (by decide +kernel)⟩
/-- `Fp2 = Fp[v]/(v² + 1)`. -/
abbrev K₂ : Type := QuadraticAlgebra K₁ (-1) 0
/-- `Fp2` is a field, because `-1` is not a square. -/
noncomputable instance : Field K₂ := inferInstance
/-- Two elements of `Fp2` are equal if both parts are. -/
instance : DecidableEq K₂ := fun a b => decidable_of_iff (a.re = b.re ∧ a.im = b.im)
  ⟨fun h => QuadraticAlgebra.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- `Y² = X³ + b`. -/
def curve {K : Type} [Field K] (b : K) : WeierstrassCurve.Affine K := ⟨0, 0, 0, 0, b⟩

/-- The curve of the first group. -/
abbrev E₁ : Type := (curve (4 : K₁)).Point
/-- The curve of the second group. -/
abbrev E₂ : Type := (curve (⟨4, 4⟩ : K₂)).Point

/-- The coordinates the byte model uses: canonical numbers, and `(0, 0)` for infinity. -/
def xy₁ : E₁ → AffinePt Nat
  | .zero => (0, 0)
  | .some x y _ => (x.val, y.val)
/-- The same for the second curve. -/
def xy₂ : E₂ → AffinePt (Nat × Nat)
  | .zero => ((0, 0), (0, 0))
  | .some x y _ => ((x.re.val, x.im.val), (y.re.val, y.im.val))

/-- Canonical coordinates. -/
def Canon₁ (P : AffinePt Nat) : Prop := P.1 < blsP ∧ P.2 < blsP
/-- Canonical coordinates, second curve. -/
def Canon₂ (P : AffinePt (Nat × Nat)) : Prop :=
  (P.1.1 < blsP ∧ P.1.2 < blsP) ∧ (P.2.1 < blsP ∧ P.2.2 < blsP)
end Midfall.Witness
