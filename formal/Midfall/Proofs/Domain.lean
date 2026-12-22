import Midfall.Gen.Plan.Protocol
import Midfall.Ir.Helpers

/-!
# Midfall.Proofs.Domain: the evaluation domain and the points of its rotations

## Purpose
The planner tests the evaluation domain of the key (`domainOk`). This file says what the test means
in number theory, and proves what the opening argument needs of it: different rows are different
points. `Coverage/` and `Algebra/` both use it. Layer: all.

## Main definitions
* `rotPoint`: the opening point of a rotation.

## Main statements
* `powVartime_eq`, `repeatSquare_eq`: the verifier's square-and-multiply and its repeated squaring
  are powers.
* `domainOk_facts`: **the test of the domain**: `ω` has order `2^k`, `ω⁻¹` is its inverse, and the
  barycentric weight is `1 / 2^k`. `domainOk_le`: `k` is at most 32.
* `rotate_zpow`: a rotation multiplies the challenge 1 by a power of `ω`.
* `rotate_inj`, `rotPoint_inj`: **two rotations with the same point at the challenge 1 are the same
  row**. `rotPoint_mul`: the point of a rotation at `x` is `x` times the one at 1.
* `r_frMod`: the scalar field's order is the number by which the contract reduces.

## Proof strategy
Powers by induction on the exponent. An element whose power `2^(k-1)` is not 1 and whose power `2^k`
is 1 has order `2^k` (`orderExactly_twoPow`), and two powers of it are equal only if the exponents
are equal modulo `2^k`.

## Assumptions
None.

## Not covered
The other checks of the planner (`Midfall/Proofs/Planned.lean`).

## References
`Midfall/Gen/Plan/Protocol.lean` (`domainOk`), `Midfall/Reference/Exec/Domain.lean`;
Rust `proofs/src/poly/domain.rs:410-418` (`rotate_omega`).
-/

set_option autoImplicit false

namespace Midfall.Proofs

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Gen

/-- The scalar field's order is the number by which the contract reduces. -/
theorem r_frMod : r = Midfall.Ir.frMod := by decide +kernel

/-! ### Powers -/

/-- **The verifier's square-and-multiply computes the power.** By induction on the exponent: its
    last binary digit is one step of the loop. -/
theorem powVartime_eq {F : Type} [Field F] (x : F) (n : ℕ) : powVartime x n = x ^ n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold powVartime at ih ⊢
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp [Nat.toDigits, Nat.toDigitsCore, Nat.digitChar]
    · rw [Nat.toDigits_of_base_le (by omega) h, List.foldl_append, ih (n / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;>
        simp [h2, Nat.digitChar, ← pow_add, ← pow_succ] <;> congr 1 <;> omega

/-- Repeated squaring is a power with a power of two. -/
theorem repeatSquare_eq {F : Type} [Field F] : ∀ (i : ℕ) (x : F),
    EvaluationDomain.new.repeatSquare i x = x ^ 2 ^ i
  | 0, x => by simp [EvaluationDomain.new.repeatSquare]
  | i + 1, x => by
      rw [EvaluationDomain.new.repeatSquare, repeatSquare_eq i, ← sq, ← pow_mul]
      congr 1; ring

variable {p : ℕ} [Fact (Nat.Prime p)]

/-! ### The test of the domain -/

/-- **What the planner's test of the domain says**: `ω` has order `2^k`, `ω⁻¹` is its inverse, and
    the barycentric weight is `1 / 2^k`. -/
theorem domainOk_facts {d : EvaluationDomain (Fr p)} (h : domainOk d = true) :
    orderExactly d.omega (2 ^ d.k) ∧ d.omega * d.omegaInv = 1 ∧
      d.barycentricWeight = ((2 ^ d.k : ℕ) : Fr p)⁻¹ := by
  simp only [domainOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    repeatSquare_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, h3, eq_inv_of_mul_eq_one_left h4⟩
  by_cases hk : d.k = 0
  · rw [hk] at h1 ⊢
    exact ⟨by simp, h1, fun m h0 hm => by simp at hm; omega⟩
  · exact orderExactly_twoPow (by omega) h1 (h2.resolve_left hk)

/-- **The domain has at most `2^32` rows**: `2^32` is the largest power of 2 that divides the order
    of the scalar field's units, so no element has order `2^k` with `k > 32`. -/
theorem domainOk_le {d : EvaluationDomain (Fr r)} (h : domainOk d = true) : d.k ≤ 32 := by
  by_contra hk
  exact no_orderExactly_above_twoAdicity (Nat.lt_of_not_le hk) ⟨_, (domainOk_facts h).1⟩

/-- The key's `ω⁻¹` is the inverse of `ω`. -/
theorem domainOk_inv {d : EvaluationDomain (Fr p)} (h : domainOk d = true) :
    d.omegaInv = d.omega⁻¹ :=
  eq_inv_of_mul_eq_one_right (domainOk_facts h).2.1

/-! ### The points of the rotations -/

/-- A rotation multiplies the challenge 1 by a power of `ω`, negative exponents included. -/
theorem rotate_zpow {d : EvaluationDomain (Fr p)} (h : domainOk d = true) (i : Rotation) :
    d.rotateOmega 1 i = d.omega ^ i.int := by
  unfold EvaluationDomain.rotateOmega
  simp only [powVartime_eq, one_mul, EvaluationDomain.getOmega, EvaluationDomain.getOmegaInv,
    domainOk_inv h]
  split
  · next h0 => conv_rhs => rw [← Int.toNat_of_nonneg h0]
               rw [zpow_natCast]
  · next h0 =>
    have : i.int = -(i.int.natAbs : Int) := by omega
    conv_rhs => rw [this]
    rw [zpow_neg, zpow_natCast, inv_pow]

/-- **Under the test of the domain, two rotations are the same point only if they are the same
    row**: equal modulo `2^k`. -/
theorem rotate_inj {d : EvaluationDomain (Fr p)} (h : domainOk d = true) {a b : Rotation}
    (he : d.rotateOmega 1 a = d.rotateOmega 1 b) : (2 ^ d.k : Int) ∣ a.int - b.int := by
  obtain ⟨ho, -⟩ := domainOk_facts h
  rw [rotate_zpow h, rotate_zpow h] at he
  have h0 := ho.ne_zero
  have h1 : d.omega ^ (a.int - b.int) = 1 := by
    rw [zpow_sub₀ h0, he, div_self (zpow_ne_zero _ h0)]
  have h2 : d.omega ^ (a.int - b.int).natAbs = 1 := by
    rcases Int.natAbs_eq (a.int - b.int) with h | h
    · rw [h, zpow_natCast] at h1; exact h1
    · rw [h, zpow_neg, zpow_natCast, inv_eq_one] at h1; exact h1
  have h3 := ho.dvd_of_pow_eq_one h2
  have h4 : ((2 ^ d.k : Nat) : Int) ∣ a.int - b.int := Int.natCast_dvd.2 h3
  simpa using h4

variable {G : Type}

/-- **An opening point**: `x · ω^i`, with `ω⁻¹` for a negative rotation, as the Reference computes
    it (`rotate_omega`, `proofs/src/poly/domain.rs:410-418`). -/
def rotPoint (vk : VerifyingKey (Fr p) G) (x : Fr p) (i : Int) : Fr p :=
  vk.domain.rotateOmega x (.value i)

/-- The point of a rotation is the challenge times the point at the challenge 1. -/
theorem rotPoint_mul (vk : VerifyingKey (Fr p) G) (x : Fr p) (i : ℤ) :
    rotPoint vk x i = x * rotPoint vk 1 i := by
  unfold rotPoint EvaluationDomain.rotateOmega
  dsimp only
  split <;> rw [one_mul]

/-- **Two rotations with one point at the challenge 1 are the same row.** -/
theorem rotPoint_inj {vk : VerifyingKey (Fr p) G} (h : domainOk vk.domain = true)
    {i j : ℤ} (e : rotPoint vk 1 i = rotPoint vk 1 j) :
    i % (2 ^ vk.domain.k : ℤ) = j % (2 ^ vk.domain.k : ℤ) :=
  (Int.modEq_iff_dvd.mpr (rotate_inj h (a := .value j) (b := .value i) e.symm))

end Midfall.Proofs
