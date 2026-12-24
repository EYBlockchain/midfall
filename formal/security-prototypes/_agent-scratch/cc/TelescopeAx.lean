/-
Counting core, part 3 (prototype): the telescoping step of a grand product over rows.

Item 5 of the prototype brief.  The step is deterministic and division-free:
from `z 0 = 1` and `z (i + 1) * B i = z i * A i` on the rows `i < N` it follows that
`z N * ∏ B i = ∏ A i`.  Nothing is assumed about the `B i` being non-zero.

What happens when some `B i = 0` (see the lemmas and examples at the end):

* the telescoped identity still holds, and with `z N = 1` it still gives `∏ B i = ∏ A i`
  (both sides are then `0`): the SOUNDNESS direction needs no non-vanishing hypothesis;
* but `z N` is no longer determined by the `A i`, `B i` (`z N = ∏ A i / ∏ B i` needs every
  `B i ≠ 0`), and an honest prover may be unable to continue the product (a row with `B i = 0`
  and `z i * A i ≠ 0` has no solution `z (i + 1)`): COMPLETENESS and uniqueness need it.

Self-contained: imports Mathlib only.  Compile with
`cd formal && lake env lean security-prototypes/counting-core/Telescope.lean`.
-/
import Mathlib

open Polynomial

namespace CountingCore

section Telescope

/-- Telescoping with an arbitrary start value, in any commutative monoid: the row rule
`z (i + 1) * B i = z i * A i` for `i < N` gives `z N * ∏ B i = z 0 * ∏ A i`. No division. -/
theorem telescope_mul_start {M : Type*} [CommMonoid M] (z A B : ℕ → M) (N : ℕ)
    (hstep : ∀ i < N, z (i + 1) * B i = z i * A i) :
    z N * ∏ i ∈ Finset.range N, B i = z 0 * ∏ i ∈ Finset.range N, A i := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ih' := ih fun i hi => hstep i (Nat.lt_succ_of_lt hi)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc z (N + 1) * ((∏ i ∈ Finset.range N, B i) * B N)
        = (z (N + 1) * B N) * ∏ i ∈ Finset.range N, B i := by
          rw [mul_comm (∏ i ∈ Finset.range N, B i) (B N), mul_assoc]
      _ = (z N * A N) * ∏ i ∈ Finset.range N, B i := by rw [hstep N (Nat.lt_succ_self N)]
      _ = (z N * ∏ i ∈ Finset.range N, B i) * A N := by
          rw [mul_assoc, mul_comm (A N), mul_assoc]
      _ = z 0 * ((∏ i ∈ Finset.range N, A i) * A N) := by rw [ih', mul_assoc]

/-- Telescoping from the start value `1`: `z 0 = 1` and the row rule on `i < N` give
`z N * ∏ B i = ∏ A i`. This is the statement of item 5 on a sequence of values. -/
theorem telescope_mul {M : Type*} [CommMonoid M] (z A B : ℕ → M) (N : ℕ) (h0 : z 0 = 1)
    (hstep : ∀ i < N, z (i + 1) * B i = z i * A i) :
    z N * ∏ i ∈ Finset.range N, B i = ∏ i ∈ Finset.range N, A i := by
  rw [telescope_mul_start z A B N hstep, h0, one_mul]

/-- Telescoping for a polynomial `z` on the rows `ω ^ i`: `z(ω^0) = 1` and
`z(ω^(i+1)) * B i = z(ω^i) * A i` for `i < N` give `z(ω^N) * ∏ B i = ∏ A i`. -/
theorem telescope_eval {K : Type*} [CommRing K] (z : K[X]) (ω : K) (A B : ℕ → K) (N : ℕ)
    (h0 : z.eval (ω ^ 0) = 1)
    (hstep : ∀ i < N, z.eval (ω ^ (i + 1)) * B i = z.eval (ω ^ i) * A i) :
    z.eval (ω ^ N) * ∏ i ∈ Finset.range N, B i = ∏ i ∈ Finset.range N, A i :=
  telescope_mul (fun i => z.eval (ω ^ i)) A B N h0 hstep

/-- If moreover the last value is `1`, the two products are equal: `∏ B i = ∏ A i`.
No `B i ≠ 0` is needed: this is the direction that soundness uses. -/
theorem prod_eq_of_telescope_of_last_eq_one {M : Type*} [CommMonoid M] (z A B : ℕ → M) (N : ℕ)
    (h0 : z 0 = 1) (hstep : ∀ i < N, z (i + 1) * B i = z i * A i) (hN : z N = 1) :
    ∏ i ∈ Finset.range N, B i = ∏ i ∈ Finset.range N, A i := by
  have h := telescope_mul z A B N h0 hstep
  rwa [hN, one_mul] at h

/-- If the last value satisfies `z N * z N = z N` (it is `0` or `1`, the halo2 end rule), then
either `∏ A i = 0` or `∏ B i = ∏ A i`. The first case is a separate bad-challenge event. -/
theorem prod_eq_zero_or_prod_eq_of_telescope {K : Type*} [CommRing K] [IsDomain K]
    (z A B : ℕ → K) (N : ℕ) (h0 : z 0 = 1) (hstep : ∀ i < N, z (i + 1) * B i = z i * A i)
    (hN : z N * z N = z N) :
    ∏ i ∈ Finset.range N, A i = 0 ∨ ∏ i ∈ Finset.range N, B i = ∏ i ∈ Finset.range N, A i := by
  have h := telescope_mul z A B N h0 hstep
  have hz : z N = 0 ∨ z N = 1 := by
    have h' : z N * (z N - 1) = 0 := by rw [mul_sub, hN, mul_one, sub_self]
    rcases mul_eq_zero.1 h' with h0' | h1'
    · exact Or.inl h0'
    · exact Or.inr (sub_eq_zero.1 h1')
  rcases hz with hz | hz
  · left
    rw [← h, hz, zero_mul]
  · right
    rwa [hz, one_mul] at h

/-- When every `B i` is non-zero (in a field), the last value is determined: it is the quotient
`∏ A i / ∏ B i`. This is the only place where the non-vanishing of the `B i` is needed. -/
theorem last_eq_div_of_telescope {K : Type*} [Field K] (z A B : ℕ → K) (N : ℕ) (h0 : z 0 = 1)
    (hstep : ∀ i < N, z (i + 1) * B i = z i * A i) (hB : ∀ i < N, B i ≠ 0) :
    z N = (∏ i ∈ Finset.range N, A i) / ∏ i ∈ Finset.range N, B i := by
  have h := telescope_mul z A B N h0 hstep
  have hprod : ∏ i ∈ Finset.range N, B i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i hi => hB i (Finset.mem_range.1 hi)
  rw [eq_div_iff hprod, h]

end Telescope

/-! ## Examples at `ZMod 17` -/

section Examples

instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- The hypotheses hold together and the conclusion is not trivial: rows `A = (2, 3)`,
`B = (3, 2)`, values `z = (1, 12, 1)` (`12 = 2 / 3` in `ZMod 17`); the products are both `6`. -/
example :
    ∏ i ∈ Finset.range 2, (fun i : ℕ => if i = 0 then (3 : ZMod 17) else 2) i
      = ∏ i ∈ Finset.range 2, (fun i : ℕ => if i = 0 then (2 : ZMod 17) else 3) i := by
  apply prod_eq_of_telescope_of_last_eq_one
    (fun i : ℕ => if i = 0 then (1 : ZMod 17) else if i = 1 then 12 else 1)
  · simp
  · intro i hi
    interval_cases i <;> decide
  · simp

/-- The polynomial form at `ω = 4` (a primitive 4th root of unity): `z = X ^ 2` takes the values
`1, -1, 1` on `ω^0, ω^1, ω^2`, and satisfies the row rule with `A i = 16 = -1`, `B i = 1`. -/
example :
    (X ^ 2 : (ZMod 17)[X]).eval ((4 : ZMod 17) ^ 2) * ∏ _i ∈ Finset.range 2, (1 : ZMod 17)
      = ∏ _i ∈ Finset.range 2, (16 : ZMod 17) := by
  apply telescope_eval (X ^ 2 : (ZMod 17)[X]) 4 (fun _ => 16) (fun _ => 1) 2
  · simp
  · intro i hi
    interval_cases i <;> simp <;> decide

/-- A row with `B 0 = 0` (and `A 0 = 0`): the row rule holds for ANY next value (here `5`), the
telescoped identity holds (`5 * 0 = 0`), but the last value is not `∏ A / ∏ B` (which is `0`). -/
example :
    (fun i : ℕ => if i = 0 then (1 : ZMod 17) else 5) 1
        * ∏ i ∈ Finset.range 1, (fun _ : ℕ => (0 : ZMod 17)) i
      = ∏ i ∈ Finset.range 1, (fun _ : ℕ => (0 : ZMod 17)) i := by
  apply telescope_mul (fun i : ℕ => if i = 0 then (1 : ZMod 17) else 5)
  · simp
  · intro i hi
    simp

/-- A row with `B 0 = 0` and `A 0 ≠ 0`: no next value `z 1` satisfies the row rule
`z 1 * 0 = 1 * 3`. An honest prover is stuck; this is a completeness matter, not soundness. -/
example : ¬ ∃ z1 : ZMod 17, z1 * 0 = 1 * 3 := by
  rintro ⟨z1, h⟩
  rw [mul_zero] at h
  exact absurd h (by decide)

end Examples

end CountingCore
#print axioms CountingCore.telescope_mul_start
#print axioms CountingCore.telescope_mul
#print axioms CountingCore.telescope_eval
#print axioms CountingCore.prod_eq_of_telescope_of_last_eq_one
#print axioms CountingCore.prod_eq_zero_or_prod_eq_of_telescope
#print axioms CountingCore.last_eq_div_of_telescope
