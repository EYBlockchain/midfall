import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Group.Equiv.TypeTags
import ArkLib.Data.GroupTheory.PrimeOrder

/-!
# Midfall.Reference.Common.Curve: the abstract pairing every statement is stated over

## Purpose
The algebraic surface of the whole development: a scalar field `ZMod p` and an asymmetric
pairing between three prime-order groups, with no particular curve. Layer: Reference (shared
helpers). Imported by most of `Midfall/Reference/Exec/`, by `Midfall/Reference/Theory/Lemmas.lean`,
and by `Midfall/Spec/Assumptions/Pairing.lean` and `Eip2537.lean`.

The Lean ecosystem has no BLS12-381 (no base field, no extension tower, no groups, no pairing),
so the development does not build a curve. It is stated over an `AdmissiblePairing` shaped like
the parameters of ArkLib's KZG, so that ArkLib's theorems apply to it. The moduli that pin the
scalar field to BLS12-381's are in `Midfall/Spec/Assumptions/Pairing.lean`.

## Main definitions
* `Fr p`: the scalar field, `ZMod p`.
* `AdmissiblePairing`: a pairing `e` that is bilinear by its type (a curried linear map
  between the additive forms of the three groups), two distinguished generators that are not
  the identity, non-degeneracy on them, and decidable equality on `G₁` and `Gₜ`.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
The class is the assumption: every statement that uses it holds for every admissible pairing,
and so for BLS12-381 as soon as BLS12-381 is one. Non-degeneracy is stated on the generators
only, which is what KZG needs (ArkLib's own hypothesis is `hpair : pairing g₁ g₂ ≠ 0`).

## References
docs/SPEC.md §2.6; docs/port-audit.md, review table "Common/" (`Fr`, `AdmissiblePairing`:
abstract); ArkLib, `ArkLib/Commitments/Functional/KZG/Basic.lean:47-52` (the parameters this
class copies).
-/

namespace Midfall

/-- The scalar field of an admissible pairing of characteristic `p`.
    For BLS12-381 this is CompPoly's `BLS12_381.ScalarField = ZMod r`. -/
abbrev Fr (p : ℕ) := ZMod p

/-- An asymmetric pairing with exactly the structure ArkLib's KZG theorems
    assume: three prime-order groups over `ZMod p`, a bilinear (by type) map,
    and non-degeneracy on the chosen generators. -/
class AdmissiblePairing {p : outParam ℕ} [Fact (Nat.Prime p)] (G₁ G₂ : Type*)
    (Gₜ : outParam Type*)
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] where
  /-- The pairing: bilinear by type. -/
  e : (Additive G₁) →ₗ[ZMod p] (Additive G₂) →ₗ[ZMod p] (Additive Gₜ)
  /-- Distinguished generator of `G₁` (the SRS base). -/
  g₁ : G₁
  /-- Distinguished generator of `G₂` (the SRS base). -/
  g₂ : G₂
  /-- `g₁` is not the identity. -/
  hG₁ : g₁ ≠ 1
  /-- `g₂` is not the identity. -/
  hG₂ : g₂ ≠ 1
  /-- Non-degeneracy on the generators: `e(g₁, g₂) ≠ 1` (written `≠ 0` in the
      additive form of `Gₜ`). -/
  hNonDeg : e (Additive.ofMul g₁) (Additive.ofMul g₂) ≠ 0
  /-- Decidable equality on `G₁` and `Gₜ`.

      These are a computability requirement, not a mathematical one. The port's
      `DualMSM.check` and `MSMKZG.check` return `Bool`, as Rust's `check` returns `bool`, and
      over an abstract group the equation `e(left, sG2) · e(right, -G2) = 1` is a bare `Prop`
      with no decision procedure. Carrying the witnesses on the class, rather than as extra
      `[DecidableEq _]` variables at each use site, means that a statement which binds
      `[AdmissiblePairing G₁ G₂ Gₜ]` (as `Midfall/Statements.lean` does) needs nothing more.
      Any concrete curve has both. -/
  decEqG₁ : DecidableEq G₁
  decEqGₜ : DecidableEq Gₜ

namespace AdmissiblePairing

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type*}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  {P : AdmissiblePairing G₁ G₂ Gₜ}

end AdmissiblePairing

end Midfall
