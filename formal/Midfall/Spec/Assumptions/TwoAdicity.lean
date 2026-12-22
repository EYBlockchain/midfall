import Midfall.Spec.Assumptions.Pairing
import Midfall.Reference.Exec.Domain
import Mathlib.FieldTheory.Finite.Basic

/-!
# Midfall.Spec.Assumptions.TwoAdicity: roots of unity in the BLS12-381 scalar field

## Purpose
`Midfall.Halo2.FieldConsts` (`Reference/Exec/Arith.lean`) is four bare data fields: `numBits`,
`s`, `rootOfUnity`, `zeta`. Nothing in the type says that `rootOfUnity` is a primitive `2^s`-th
root of unity or that `zeta` has order 3, and a wrong value changes the evaluation domain and the
coset without any error. This file states those conditions (`FieldConsts.IsWellFormed`), proves
them for the real scalar field, and proves the facts about domains that depend on them. Layer:
Spec, named assumptions (SPEC §3). Imported by `Spec/Supported.lean`, which uses `orderExactly`
for the key's domain condition.

A condition of the form `omega ^ (2^k) = 1` alone is satisfied by `omega = 1`, which is not a
domain generator; the conditions here ask for order exactly `2^k`.

## Main definitions
* `orderExactly x n`: `x` has multiplicative order exactly `n`.
* `FieldConsts.IsWellFormed`: the root has order exactly `2^s`, `zeta` has order 3, `s` is
  below `numBits`.
* `frRootOfUnity`, `frDelta`, `frZeta`, `frFc`: the BLS12-381 scalar field's constants, with
  Rust's values; `frOmega4`,
  `frOmega4Inv`, `frInv4`: an order-4 element and two inverses as literals.
* `fc13`, `fc1009Real`: small fields that carry both conditions.
* The `…Kats_ok` Booleans: the same facts as computations; `gap_lIRange_closed_form` names a
  lemma that is not proved.

## Main statements
* `orderExactly_twoPow`: two squaring facts (`x^(2^s) = 1`, `x^(2^(s-1)) ≠ 1`) give order
  exactly `2^s`; `FieldConsts.isWellFormed_of` turns five literal checks into `IsWellFormed`.
* `twoAdicity_r`, `twoPow_dvd_r_sub_one_iff`: `r - 1 = 2^32 · odd`, so `Fr r` has a `2^k`-th
  root of unity exactly when `k ≤ 32` (`exists_orderExactly_twoPow`,
  `no_orderExactly_above_twoAdicity`).
* `frFc_isWellFormed`: the real constants are well formed, proved in the kernel.
* `not_isWellFormed_at_one`: `omega = 1` is rejected.
* `fc17_no_element_of_order_three`: `ZMod 17` has no element of order 3, so no `zeta` works there.
* `rotate_omega_mod_form`: `ω^((i + rot) % n) = ω^i · ω^rot` needs only `ω^n = 1`;
  `rotate_omega_neg`: rotating by `-j` is multiplying by `ω^(n-j)`, which needs exact order.
* `zH_vanishes_iff`, `xNotRoot_iff`: for `ω` of order exactly `2^k`, the `2^k`-th roots of unity
  are exactly the powers `ω^i`, `i < 2^k`; so `x^n ≠ 1` says that `x` is not a domain point.
* `lIRange_common_eq_zero`: at a domain point the common factor of `lIRange` is zero.

## Proof strategy
Everything at the real modulus `r` is discharged by the kernel (`decide`), not by
`native_decide`. Pinning a primitive root takes `root^(2^32) = 1` and `root^(2^31) = -1`, i.e.
32 modular squarings of a 255-bit number, which the kernel's GMP-backed `Nat` arithmetic does
quickly. `decide` does not reduce `ZMod.inv` at 255 bits, so every inverse is carried as a
literal and proved by a multiplication (`frInv4 * 4 = 1`), and `a = b⁻¹` is obtained through
`inv_eq_of_mul_eq_one_left`. `orderExactly_twoPow` goes through Mathlib's `orderOf` on units;
`zH_vanishes_iff` is an induction on `k` through the unique element of order 2, so it needs no
polynomial root counting. The small fields (`ZMod 13`, `17`, `1009`) are exhibited next to `Fr r`
because there both conditions can be seen to hold or fail.

`EvaluationDomain.rotateOmega` multiplies by `powVartime omega r`, which folds over
`Nat.toDigits 2 r` (the printing digits from Lean core, with no value characterisation in core
or Mathlib). The lemmas here are therefore stated with `^`, and the bridge
`powVartime x n = x ^ n` is not proved; it is the reason no lemma here mentions `rotateOmega`.

## Assumptions
`FieldConsts.IsWellFormed` is the hypothesis the domain facts take. Its real-world meaning: the
constants are the ones of BLS12-381's scalar field, as Rust's `ff::PrimeField` and
`WithSmallOrderMulGroup<3>` give them for `midnight_curves::Fq`. If it were false, the domain the
port builds would not be a subgroup of order `n`, the vanishing argument `x^n ≠ 1` would not
rule out the domain points, and the coset used for the extended domain would be wrong. It is
proved, not assumed, for the real constants (`frFc_isWellFormed`); the key's own `omega` is
checked by the generator (SPEC §2.6, "Domain").

## References
docs/SPEC.md §2.6, §11. Rust: `proofs/src/poly/domain.rs:42` (`1u64 << k`), `:53`
(`extended_k <= F::S`), `:55-63` and `:71-76` (the squaring chain), `:448-473` (`l_i_range`);
`proofs/src/plonk/mod.rs:168-173` (`read_from_cs` rejects `k > F::S`).
-/

namespace Midfall.Assumptions
open Midfall Midfall.Halo2

variable {F : Type} [Field F]

/-- `0 < 2^n`, phrased once so `omega` never has to look at a power. -/
theorem twoPow_pos (n : ℕ) : 0 < 2 ^ n :=
  Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.one_le_pow n 2 (by decide))

/-! ### The order predicate, and why it is not `orderOf` -/

/-- `x` has multiplicative order exactly `n`: `n` is positive, `x ^ n = 1`, and no smaller
    positive power is 1.

    Stated on the field rather than as Mathlib's `orderOf` on `Fˣ` for one practical
    reason: the exhibits that have to check this are equalities of field elements that
    `decide` can reduce, and `orderOf (Units.mk0 x hx)` would put a unit coercion between
    the statement and the computation. `orderExactly_twoPow` below is the bridge from the
    two decidable squaring facts to this predicate, and it goes through `orderOf`
    internally, so nothing is lost: the divisibility law `orderExactly.dvd_of_pow_eq_one`
    is the same content as Lagrange's theorem for the element. -/
def orderExactly (x : F) (n : ℕ) : Prop :=
  0 < n ∧ x ^ n = 1 ∧ ∀ m : ℕ, 0 < m → m < n → x ^ m ≠ 1

/-- An exact order is positive. -/
theorem orderExactly.pos {x : F} {n : ℕ} (h : orderExactly x n) : 0 < n := h.1
/-- An element raised to its exact order is 1. -/
theorem orderExactly.pow_eq_one {x : F} {n : ℕ} (h : orderExactly x n) : x ^ n = 1 := h.2.1
/-- No positive exponent below the exact order sends the element to 1. -/
theorem orderExactly.pow_ne_one {x : F} {n : ℕ} (h : orderExactly x n)
    {m : ℕ} (h0 : 0 < m) (hm : m < n) : x ^ m ≠ 1 := h.2.2 m h0 hm

/-- An element with an exact order is non-zero (`0 ^ n = 0 ≠ 1` for `n > 0`). -/
theorem orderExactly.ne_zero {x : F} {n : ℕ} (h : orderExactly x n) : x ≠ 0 := by
  intro hx
  have : (0 : F) = 1 := by rw [← h.2.1, hx, zero_pow (Nat.ne_of_gt h.1)]
  exact zero_ne_one this

/-- The divisibility law: the order divides every exponent that reaches 1. -/
theorem orderExactly.dvd_of_pow_eq_one {x : F} {n : ℕ} (h : orderExactly x n)
    {m : ℕ} (hm : x ^ m = 1) : n ∣ m := by
  have key : x ^ (m % n) = 1 := by
    have : x ^ m = x ^ (n * (m / n) + m % n) := by rw [Nat.div_add_mod]
    rw [this, pow_add, pow_mul, h.2.1, one_pow, one_mul] at hm
    exact hm
  by_contra hne
  have hpos : 0 < m % n :=
    Nat.pos_of_ne_zero (fun hrw => hne (Nat.dvd_of_mod_eq_zero hrw))
  exact h.2.2 _ hpos (Nat.mod_lt _ h.1) key

/-- A power of the element is 1 exactly when the exponent is a multiple of the order. -/
theorem orderExactly.pow_eq_one_iff {x : F} {n : ℕ} (h : orderExactly x n)
    {m : ℕ} : x ^ m = 1 ↔ n ∣ m :=
  ⟨fun hm => h.dvd_of_pow_eq_one hm, fun ⟨q, hq⟩ => by rw [hq, pow_mul, h.2.1, one_pow]⟩

/-- Exponents can be reduced modulo the exact order. -/
theorem orderExactly.pow_mod {x : F} {n : ℕ} (h : orderExactly x n) {m : ℕ} :
    x ^ (m % n) = x ^ m := by
  have : x ^ m = x ^ (n * (m / n) + m % n) := by rw [Nat.div_add_mod]
  rw [pow_add, pow_mul, h.2.1, one_pow, one_mul] at this
  exact this.symm

/-- What exactness buys: the `n` powers are distinct on `[0, n)`. At `omega := 1` this is
    false. -/
theorem orderExactly.pow_inj_on {x : F} {n : ℕ} (h : orderExactly x n)
    {i j : ℕ} (hi : i < n) (hj : j < n) : x ^ i = x ^ j ↔ i = j := by
  -- The backward direction is `rfl`. Forward, compare `i` and `j`: if `i < j`, then `x ^ j = x ^ (j
  -- - i) * x ^ i`, and cancelling the non-zero `x ^ i` gives `x ^ (j - i) = 1` with `0 < j - i <
  -- n`, which exactness forbids; `i > j` is symmetric.
  constructor
  · intro heq
    rcases Nat.lt_trichotomy i j with hlt | he | hgt
    · exfalso
      have hsum : j - i + i = j := Nat.sub_add_cancel (Nat.le_of_lt hlt)
      have hprod : x ^ j = x ^ (j - i) * x ^ i :=
        (congrArg (x ^ ·) hsum).symm.trans (pow_add x (j - i) i)
      have hc : x ^ (j - i) * x ^ i = 1 * x ^ i :=
        hprod.symm.trans (heq.symm.trans (one_mul _).symm)
      have h1 : x ^ (j - i) = 1 := mul_right_cancel₀ (pow_ne_zero i h.ne_zero) hc
      exact h.pow_ne_one (by omega) (by omega) h1
    · exact he
    · exfalso
      have hsum : i - j + j = i := Nat.sub_add_cancel (Nat.le_of_lt hgt)
      have hprod : x ^ i = x ^ (i - j) * x ^ j :=
        (congrArg (x ^ ·) hsum).symm.trans (pow_add x (i - j) j)
      have hc : x ^ (i - j) * x ^ j = 1 * x ^ j :=
        hprod.symm.trans (heq.trans (one_mul _).symm)
      have h1 : x ^ (i - j) = 1 := mul_right_cancel₀ (pow_ne_zero j h.ne_zero) hc
      exact h.pow_ne_one (by omega) (by omega) h1
  · intro he; subst he; rfl

/-- The decidable discharge rule for a 2-power order: the top squaring is 1 and the one
    immediately below it is not 1. The second half is what makes this non-vacuous; a
    check of the first half alone is satisfied by `omega := 1`. -/
theorem orderExactly_twoPow {x : F} [Fintype F] {s : ℕ}
    (hs : 1 ≤ s) (h1 : x ^ 2 ^ s = 1) (h2 : x ^ 2 ^ (s - 1) ≠ 1) : orderExactly x (2 ^ s) := by
  -- `x` is non-zero (else `0 = 1`), so it is a unit `u`. The order of `u` divides `2 ^ s`, so it is
  -- `2 ^ j` with `j ≤ s` (`Nat.dvd_prime_pow`); `j < s` would make `x ^ 2 ^ (s - 1) = 1`, against
  -- `h2`, so the order is `2 ^ s`. Then any `m` with `x ^ m = 1` is a multiple of `2 ^ s`, so no
  -- `m` in `(0, 2^s)` reaches 1.
  have hx : x ≠ 0 := by
    intro h
    have : (0 : F) = 1 := by
      rw [← h1, h, zero_pow (Nat.ne_of_gt (Nat.one_le_pow s 2 (by decide)))]
    exact zero_ne_one this
  classical
  let u : Fˣ := Units.mk0 x hx
  have hcoe : ∀ m : ℕ, ((u ^ m : Fˣ) : F) = x ^ m := fun m => by simp [u]
  have hord : orderOf u = 2 ^ s := by
    have hd : orderOf u ∣ 2 ^ s :=
      orderOf_dvd_of_pow_eq_one (Units.ext ((hcoe (2 ^ s)).trans h1))
    obtain ⟨j, hj, heq⟩ : ∃ j ≤ s, orderOf u = 2 ^ j := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    rcases Nat.lt_or_eq_of_le hj with hjt | hj2
    · exfalso
      have hle : j ≤ s - 1 := by omega
      have hdvd : orderOf u ∣ 2 ^ (s - 1) := by
        rw [heq]
        exact Nat.pow_dvd_pow 2 hle
      have hpow : u ^ 2 ^ (s - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
      exact h2 ((hcoe (2 ^ (s - 1))).symm.trans (congrArg Units.val hpow))
    · exact heq.trans (congrArg (2 ^ ·) hj2)
  refine ⟨twoPow_pos s, h1, ?_⟩
  intro m hm0 hmn hme
  have : orderOf u ∣ m :=
    orderOf_dvd_of_pow_eq_one (Units.ext ((hcoe m).trans hme))
  rw [hord] at this
  exact absurd (Nat.le_of_dvd hm0 this) (by omega)

/-- The unique element of order 2 in a field. Used by `zH_vanishes_iff` and by the
    `omega ^ 2^(s-1) = -1` exhibits. -/
theorem eq_one_or_neg_one_of_sq_eq_one {F : Type} [Field F] {z : F} (hz : z ^ 2 = 1) :
    z = 1 ∨ z = -1 := by
  have hfac : (z - 1) * (z + 1) = 0 := by
    calc (z - 1) * (z + 1) = z * z + z * 1 - 1 * z - 1 * 1 := by ring
      _ = z ^ 2 - 1 := by ring
      _ = 0 := by rw [hz]; exact sub_self _
  rcases eq_zero_or_eq_zero_of_mul_eq_zero hfac with h | h
  · left; exact sub_eq_zero.mp h
  · right; exact eq_neg_of_add_eq_zero_left h


end Midfall.Assumptions

/-! ### The well-formedness hypothesis on field constants -/

namespace Midfall.Halo2.FieldConsts
open Midfall Assumptions

/-- The conditions on a field's constants, as a structure of propositions. They constrain
    what proofs may assume, not what the verifier computes; Rust checks none of them at run
    time either.

    `root_order` is the main one: order exactly `2^fc.s`, not "a divisor of".
    `zeta_order` is what `EvaluationDomain.new` needs for the coset generator
    (`g_coset`, `g_coset_inv = zeta^2`, and the non-zero `t_evaluations`), and it is
    the half that `ZMod 17` cannot supply.
    `numBits_gt_s` is the bound behind Rust's `domain.rs:53` assertion
    (`extended_k <= F::S`, and `S < NUM_BITS` for every real field). -/
structure IsWellFormed {F : Type} [Field F] (fc : FieldConsts F) : Prop where
  root_order : orderExactly fc.rootOfUnity (2 ^ fc.s)
  zeta_order : orderExactly fc.zeta 3
  numBits_gt_s : fc.s < fc.numBits

/-- The discharge rule: five literal checks. -/
theorem isWellFormed_of {F : Type} [Field F] [Fintype F] {fc : FieldConsts F}
    (hs : 1 ≤ fc.s) (hr1 : fc.rootOfUnity ^ 2 ^ fc.s = 1)
    (hr2 : fc.rootOfUnity ^ 2 ^ (fc.s - 1) ≠ 1) (hz1 : fc.zeta ^ 3 = 1)
    (hz2 : fc.zeta ≠ 1) (hnb : fc.s < fc.numBits) : fc.IsWellFormed :=
  -- Build the structure field by field. The root's order is `orderExactly_twoPow`. For `zeta`'s
  -- order 3, the only exponents to rule out are 1 and 2: `zeta ^ 1 = 1` contradicts `hz2`, and
  -- `zeta ^ 2 = 1` gives `zeta = zeta ^ 2 * zeta = zeta ^ 3 = 1`, again contradicting `hz2`.
  { root_order := orderExactly_twoPow hs hr1 hr2
    zeta_order := ⟨by omega, hz1, fun m hm0 hmn hme => by
        have hcase : m = 1 ∨ m = 2 := by omega
        rcases hcase with rfl | rfl
        · exact hz2 (by simpa using hme)
        · have : fc.zeta = 1 := calc fc.zeta = fc.zeta ^ 2 * fc.zeta := by rw [hme, one_mul]
            _ = fc.zeta ^ 3 := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one]
            _ = 1 := hz1
          exact hz2 this⟩
    numBits_gt_s := hnb }

end Midfall.Halo2.FieldConsts

namespace Midfall.Halo2.FieldConsts.IsWellFormed
open Midfall Assumptions

/-- The two-level squaring chain of `EvaluationDomain.new` (`domain.rs:55-63`, then
    `:71-76`): `extended_omega` is `root^(2^(S-extended_k))` and `omega` is that squared
    `extended_k - k` more times, so the composite exponent is `2^(S-k)`. The result has order
    exactly `2^k`. -/
theorem orderExactly_shrink {F : Type} [Field F] {fc : FieldConsts F}
    (h : fc.IsWellFormed) {k : ℕ} (hk : k ≤ fc.s) :
    orderExactly (fc.rootOfUnity ^ 2 ^ (fc.s - k)) (2 ^ k) := by
  -- The power `2 ^ (s - k) * 2 ^ k` is `2 ^ s`, so the shrunk element reaches 1 at `2 ^ k`. If it
  -- reached 1 at some `0 < m < 2 ^ k`, the root would reach 1 at `2 ^ (s - k) * m`, a multiple of
  -- `2 ^ s` (`dvd_of_pow_eq_one`); cancelling `2 ^ (s - k)` makes `m` a positive multiple of `2 ^
  -- k`, so `m ≥ 2 ^ k`, a contradiction.
  have hs := h.root_order
  refine ⟨twoPow_pos k, ?_, ?_⟩
  · have e : 2 ^ (fc.s - k) * 2 ^ k = 2 ^ fc.s := by
      rw [Nat.mul_comm, ← pow_add, Nat.add_sub_of_le hk]
    rw [← pow_mul, e]
    exact hs.pow_eq_one
  · intro m hm0 hmn hme
    have hd : 2 ^ fc.s ∣ 2 ^ (fc.s - k) * m :=
      hs.dvd_of_pow_eq_one (by rw [pow_mul]; exact hme)
    obtain ⟨t, ht⟩ := hd
    have hm : m = 2 ^ k * t :=
      Nat.mul_left_cancel (twoPow_pos (fc.s - k)) <| by
        rw [ht, ← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [hm] at hm0
      omega
    have hle : 2 ^ k ≤ m := by
      rw [hm]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ht0)
    exact absurd hle (by omega)


/-- The consumer of `numBits_gt_s`: a domain of any admissible `k` fits inside the field's
    own bit width. Rust needs this at `domain.rs:42`, where `1u64 << k` overflows for
    `k >= 64`, and at `plonk/mod.rs:168-173`, where `read_from_cs` rejects `k > F::S`; the
    port's note on `EvaluationDomain.new` records that the panic is unreachable because of
    that rejection. -/
theorem twoPow_lt_twoPow_numBits {F : Type} [Field F] {fc : FieldConsts F}
    (h : fc.IsWellFormed) {k : ℕ} (hk : k ≤ fc.s) : 2 ^ k < 2 ^ fc.numBits := by
  have hle : 2 ^ k ≤ 2 ^ fc.s := by
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact Nat.le_of_lt (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) hlt)
    · exact le_refl _
  calc 2 ^ k ≤ 2 ^ fc.s := hle
    _ < 2 ^ fc.numBits := Nat.pow_lt_pow_of_lt (by decide : 1 < 2) h.numBits_gt_s
end Midfall.Halo2.FieldConsts.IsWellFormed

/-! ### The two-adicity of the BLS12-381 scalar field -/

namespace Midfall.Assumptions
open Midfall Midfall.Halo2

/-- The odd part of `r - 1`: `r - 1 = 2^32 * rOddPart`. -/
def rOddPart : ℕ := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff

/-- The two-adicity computation, as a kernel check rather than a claim: `r - 1` is
    exactly `2^32` times an odd number. -/
theorem r_sub_one_eq : r - 1 = 2 ^ 32 * rOddPart := by decide

/-- The odd part of `r - 1` is odd. -/
theorem rOddPart_odd : rOddPart % 2 = 1 := by decide

/-- The legitimate range, forward half: `2^32` divides `r - 1` and `2^33` does not. -/
theorem twoAdicity_r : 2 ^ 32 ∣ r - 1 ∧ ¬ 2 ^ 33 ∣ r - 1 := by
  -- The first half is `r_sub_one_eq`. For the second, `2 ^ 33 * t = 2 ^ 32 * rOddPart` cancels to
  -- `rOddPart = 2 * t`, so `rOddPart` would be even, against `rOddPart_odd`.
  refine ⟨?_, ?_⟩
  · rw [r_sub_one_eq]
    exact ⟨rOddPart, rfl⟩
  · intro h
    obtain ⟨t, ht⟩ := h
    rw [r_sub_one_eq] at ht
    have e33 : (2 : ℕ) ^ 33 = 2 ^ 32 * 2 := by
      rw [show (33 : ℕ) = 32 + 1 by rfl, Nat.pow_succ]
    rw [e33, Nat.mul_assoc] at ht
    have heq : rOddPart = 2 * t := Nat.mul_left_cancel (twoPow_pos 32) ht
    have hodd : rOddPart % 2 = 0 := by omega
    have ho : rOddPart % 2 = 1 := rOddPart_odd
    omega

/-- The order of any element of `Fr rˣ` divides `r - 1` (Lagrange, via Fermat). -/
theorem orderExactly_dvd_r_sub_one {n : ℕ} (x : Fr r) (h : orderExactly x n) : n ∣ r - 1 :=
  h.dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h.ne_zero)

/-- The legitimate range, complete: `Fr r` has a `2^k`-th root of unity iff `k <= 32`.
    The backward direction is `exists_orderExactly_twoPow` below. -/
theorem twoPow_dvd_r_sub_one_iff (k : ℕ) : 2 ^ k ∣ r - 1 ↔ k ≤ 32 := by
  -- Forward, by contradiction: `k > 32` makes `2 ^ 33` divide `2 ^ k`, hence `r - 1`, against
  -- `twoAdicity_r`. Backward: `2 ^ k` divides `2 ^ 32`, which divides `r - 1 = 2^32 * rOddPart`.
  constructor
  · intro hd
    by_contra hgt
    have h33 : 2 ^ 33 ∣ r - 1 :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd
    exact (twoAdicity_r.2 h33)
  · intro hk
    rw [r_sub_one_eq]
    exact (Nat.pow_dvd_pow 2 hk).mul_right rOddPart

/-- No `2^k`-th primitive root exists above the two-adicity: the other half of the k-range
    claim, as a theorem. -/
theorem no_orderExactly_above_twoAdicity {k : ℕ} (hk : 32 < k) :
    ¬ ∃ x : Fr r, orderExactly x (2 ^ k) := by
  intro ⟨x, hx⟩
  have hd : 2 ^ k ∣ r - 1 := orderExactly_dvd_r_sub_one x hx
  rw [twoPow_dvd_r_sub_one_iff] at hd
  omega

/-! ### The exhibit at the real field -/

/-- Rust's `Fq::ROOT_OF_UNITY` (`curves/src/bls12_381/fq.rs:70-77`, stored there in Montgomery
    form), a primitive `2^32`-th root of unity: `7^rOddPart`, where 7 is Rust's
    `MULTIPLICATIVE_GENERATOR` (`fq.rs:33`, `:531`). Every domain of a Rust key is made from it
    (`EvaluationDomain.new`); `midfall-corpus` compares the domains' generators with 23 recorded
    keys. Checked here by the kernel. -/
def frRootOfUnity : Fr r :=
  0x16a2a19edfe81f20d09b681922c813b4b63683508c2280b93829971f439f0d2b

/-- Rust's `Fq::DELTA` (`curves/src/bls12_381/fq.rs:490-499`): `7^(2^32)`, a generator of the
    subgroup of odd order `rOddPart`. The permutation argument tells the columns apart by its
    powers, and the generated contract contains it as a constant. -/
def frDelta : Fr r :=
  0x08634d0aa021aaf843cab354fabb0062f6502437c6a09c006c083479590189d7

/-- `frDelta` is `7^(2^32)`. -/
theorem frDelta_eq : frDelta = 7 ^ 2 ^ 32 := by decide

/-- An element of order 3 in `Fr r`: `2^((r-1)/3)`. Exists because 3 divides `r - 1`,
    which is what `ZMod 17` cannot do: `17 - 1 = 16` is not a multiple of 3. -/
def frZeta : Fr r := 0xac45a4010001a40200000000ffffffff

/-- The BLS12-381 scalar field's `FieldConsts`. `numBits := 255` is the scalar field's bit
    width (the truncated challenge width `divCeil (divCeil 255 8) 2 = 16` bytes follows from
    it), and `s := 32` is the two-adicity proved above. -/
def frFc : FieldConsts (Fr r) :=
  { numBits := 255, s := 32, rootOfUnity := frRootOfUnity, zeta := frZeta }

/-- The root's `2^32`-th power is 1. -/
theorem frRoot_pow_top : frRootOfUnity ^ 2 ^ 32 = 1 := by decide
/-- The root's `2^31`-st power is -1. -/
theorem frRoot_pow_prev : frRootOfUnity ^ 2 ^ 31 = -1 := by decide
/-- The root's `2^31`-st power is not 1. -/
theorem frRoot_pow_prev_ne : frRootOfUnity ^ 2 ^ 31 ≠ 1 := by decide
/-- `frZeta` cubed is 1. -/
theorem frZeta_cube : frZeta ^ 3 = 1 := by decide
/-- `frZeta` is not 1. -/
theorem frZeta_ne_one : frZeta ≠ 1 := by decide

/-- The real scalar field's constants are well formed, at the real modulus, proved in the
    kernel. -/
theorem frFc_isWellFormed : frFc.IsWellFormed :=
  Midfall.Halo2.FieldConsts.isWellFormed_of (by decide) frRoot_pow_top frRoot_pow_prev_ne
    frZeta_cube frZeta_ne_one (by decide)

/-- Every legitimate `k <= 32` is attained: the element of order exactly `2^k` is the
    port's own two-level squaring of the primitive root. -/
theorem exists_orderExactly_twoPow {k : ℕ} (hk : k ≤ 32) :
    ∃ x : Fr r, orderExactly x (2 ^ k) :=
  ⟨frRootOfUnity ^ 2 ^ (32 - k), frFc_isWellFormed.orderExactly_shrink hk⟩

/-- The degenerate value `omega := 1` does not have order `2^32`, so no field constants
    carrying it are well formed. -/
theorem not_isWellFormed_at_one :
    ¬ ({ numBits := 255, s := 32, rootOfUnity := 1, zeta := frZeta } :
        FieldConsts (Fr r)).IsWellFormed := by
  intro h
  have h1 : orderExactly (1 : Fr r) (2 ^ 32) := h.root_order
  have hp32 : 0 < 2 ^ 32 := twoPow_pos 32
  have hlt : 1 < 2 ^ 32 := by omega
  have hb1 : (1 : Fr r) ^ 1 ≠ 1 := h1.pow_ne_one (m := 1) (by decide) hlt
  exact hb1 (by simp)

/-- An order-4 element, for size-4 test domains, and the two facts that make it a generator:
    fourth power 1, square not 1. -/
def frOmega4 : Fr r := frRootOfUnity ^ 2 ^ 30

/-- The fourth power of the order-4 generator is 1. -/
theorem frOmega4_pow : frOmega4 ^ 4 = 1 := by decide
/-- The square of the order-4 generator is not 1. -/
theorem frOmega4_sq_ne : frOmega4 ^ 2 ≠ 1 := by decide
/-- The order-4 generator has order exactly 4, by shrinking the primitive root. -/
theorem frOmega4_order : orderExactly frOmega4 (2 ^ 2) := by
  have hdef : frOmega4 = frRootOfUnity ^ 2 ^ (32 - 2) := rfl
  rw [hdef]
  exact frFc_isWellFormed.orderExactly_shrink (by decide)

/-- The inverse of the order-4 generator, and of 4 itself, as literals: `decide` cannot
    reduce `⁻¹` at 255-bit `r`, so the inverse is carried as a number and proved by a
    multiplication. `frOmega4Inv = -frOmega4` is the mathematical content (a square root
    of -1 inverts itself up to sign), and `frInv4 * 4 = 1` gives the barycentric weight
    `(2^2)⁻¹` of a size-4 domain through `inv_eq_of_mul_eq_one_left`. -/
def frOmega4Inv : Fr r :=
  0x73eda753299d7d47a5e80b39939ed33467baa40089fb5bfefffeffff00000001

def frInv4 : Fr r :=
  0x56f23d7e5f361df6266b620607396203fece3b023ffec4ff3fffffff40000001

/-- `frOmega4Inv` is the inverse of `frOmega4`. -/
theorem frOmega4Inv_mul : frOmega4Inv * frOmega4 = 1 := by decide
/-- `frInv4` times 4 is 1. -/
theorem frInv4_mul : frInv4 * 4 = 1 := by decide
/-- `frInv4` is the field inverse of 4. -/
theorem frInv4_eq_inv : frInv4 = (4 : Fr r)⁻¹ :=
  (inv_eq_of_mul_eq_one_left frInv4_mul).symm

/-! ### The small fields: where the two conditions can and cannot both hold -/

local instance fact17 : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance fact13 : Fact (Nat.Prime 13) := ⟨by decide⟩
set_option maxRecDepth 100000 in
local instance fact1009 : Fact (Nat.Prime 1009) := ⟨by decide⟩

/-- In `ZMod 17` the root condition can be met: 3 has order exactly 16 = 2^4. -/
theorem fc17_root_order : orderExactly (3 : Fr 17) (2 ^ 4) :=
  orderExactly_twoPow (by decide) (by decide) (by decide)

/-- In `ZMod 17` the zeta condition cannot be met by any value: 17 - 1 = 16 is not divisible
    by 3, so `ZMod 17` has no element of order 3. -/
theorem fc17_no_element_of_order_three : ∀ z : Fr 17, z ^ 3 = 1 → z = 1 := by decide

/-- The smallest field that carries both conditions: `13 - 1 = 12 = 2^2 * 3`, so
    `rootOfUnity := 5` has order exactly 4 and `zeta := 3` has order exactly 3. It is four
    bits wide, so every check is instant. -/
def fc13 : FieldConsts (Fr 13) :=
  { numBits := 4, s := 2, rootOfUnity := 5, zeta := 3 }

/-- The `ZMod 13` constants are well formed, by five `decide` checks. -/
theorem fc13_isWellFormed : fc13.IsWellFormed :=
  Midfall.Halo2.FieldConsts.isWellFormed_of (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- `ZMod 1009` carries both conditions at `s = 4` (`1009 - 1 = 2^4 * 63`), so it can exhibit
    a size-16 domain. `Exec/Kzg/MultiOpen.lean`'s `fc1009` carries these values, and its
    `moFc1009WellFormed_ok` re-checks them. -/
def fc1009Real : FieldConsts (Fr 1009) :=
  { numBits := 10, s := 4, rootOfUnity := 62, zeta := 374 }

/-- The `ZMod 1009` constants are well formed, by five `decide` checks. -/
theorem fc1009Real_isWellFormed : fc1009Real.IsWellFormed :=
  Midfall.Halo2.FieldConsts.isWellFormed_of (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Earlier placeholder constants for `ZMod 1009` (`rootOfUnity := 3, zeta := 2` at `s := 4`)
    are not well formed: 3 has order 168 mod 1009 and 2 has order 504. This theorem and the
    next record it, and `smallFieldKats_ok` checks the same as a computation. -/
theorem fc1009Placeholder_root_fails :
    ¬ orderExactly (3 : Fr 1009) (2 ^ 4) := by
  intro h
  exact (by decide : ¬ ((3 : Fr 1009) ^ 16 = 1)) h.pow_eq_one

/-- The old placeholder `zeta := 2` does not have order 3 in `ZMod 1009`. -/
theorem fc1009Placeholder_zeta_fails :
    ¬ orderExactly (2 : Fr 1009) 3 := by
  intro h
  exact (by decide : ¬ ((2 : Fr 1009) ^ 3 = 1)) h.pow_eq_one

/-! ### The rotation and vanishing lemmas -/

/-- `omega ^ n = 1` alone is enough to reduce an exponent mod `n`, so this applies to any
    generator whose order merely divides `n`, including the degenerate `omega = 1`. Exact
    order is needed elsewhere: in `zH_vanishes_iff` and `rotate_omega_neg`. -/
theorem pow_eq_pow_mod_of_pow_eq_one {F : Type} [Field F] (w : F) {n : ℕ}
    (_hn : 0 < n) (h : w ^ n = 1) (m : ℕ) : w ^ (m % n) = w ^ m := by
  have : w ^ m = w ^ (n * (m / n) + m % n) := by rw [Nat.div_add_mod]
  rw [pow_add, pow_mul, h, one_pow, one_mul] at this
  exact this.symm

/-- The reduced-index rotation form `omega^((i+rot) % n) = omega^i * omega^rot`. It needs
    only `omega ^ n = 1`; `Reference/Theory/Lemmas.lean` has the unreduced form
    (`rotate_omega_eq`). -/
theorem rotate_omega_mod_form {F : Type} [Field F] (w : F) {n : ℕ}
    (hn : 0 < n) (h : w ^ n = 1) (i rot : ℕ) :
    w ^ ((i + rot) % n) = w ^ i * w ^ rot := by
  rw [pow_eq_pow_mod_of_pow_eq_one w hn h (i + rot), pow_add]

/-- The negative branch of `rotateOmega`: rotating by `-j` is multiplying by
    `omega^(n-j)`. This one needs exactness: `n - j` is the right index only when the
    powers do not repeat before `n`. It ties powers of `omegaInv` to the contract's walk
    over `OMEGA_INV_TO_L`. -/
theorem rotate_omega_neg {F : Type} [Field F] {w : F} {n : ℕ} (h : orderExactly w n)
    (j : ℕ) (_hj : 0 < j) (hj' : j < n) : w⁻¹ ^ j = w ^ (n - j) := by
  rw [inv_pow, inv_eq_of_mul_eq_one_right]
  have hsum : j + (n - j) = n := Nat.add_sub_of_le (Nat.le_of_lt hj')
  calc w ^ j * w ^ (n - j) = w ^ (j + (n - j)) := (pow_add w j (n - j)).symm
    _ = w ^ n := by rw [hsum]
    _ = 1 := h.pow_eq_one

/-- Halving a 2-power order: if `w` has order exactly `2^(k+1)` then `w^2` has order
    exactly `2^k`. This is the inner squaring step of `EvaluationDomain.new` in
    isolation. -/
theorem orderExactly.pow_two {F : Type} [Field F] {w : F} {k : ℕ}
    (h : orderExactly w (2 ^ k.succ)) : orderExactly (w ^ 2) (2 ^ k) := by
  have e : 2 * 2 ^ k = 2 ^ k.succ := by rw [Nat.mul_comm, Nat.pow_succ]
  refine ⟨twoPow_pos k, ?_, ?_⟩
  · rw [← pow_mul, e]; exact h.pow_eq_one
  · intro m hm0 hmn hme
    have h2m : 2 * m < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left hmn (by decide)
    rw [e] at h2m
    exact h.pow_ne_one (by omega) h2m (by rw [pow_mul]; exact hme)

/-- The induction behind `zH_vanishes_iff`, stated with the order hypothesis as an
    argument so the induction can generalise over it. -/
theorem twoPow_roots_are_powers {F : Type} [Field F] :
    ∀ (k : ℕ) (w : F), orderExactly w (2 ^ k) → ∀ (x : F), x ^ 2 ^ k = 1 →
      ∃ i : ℕ, i < 2 ^ k ∧ x = w ^ i := by
  -- Induction on `k`, for every root `w`. The zero case is `x = 1 = w ^ 0`. For `k + 1`: `w ^ 2`
  -- has order `2 ^ k` and `x ^ 2` is a `2^k`-th root of 1, so `x ^ 2 = (w ^ 2) ^ t` for some `t < 2
  -- ^ k`. Then `x / w ^ t` squares to 1, so it is 1 or -1 (`eq_one_or_neg_one_of_sq_eq_one`). If 1,
  -- `x = w ^ t`; if -1, `x = -(w ^ t) = w ^ (2 ^ k + t)`, because `w ^ 2 ^ k = -1` (it squares to 1
  -- and is not 1).
  intro k
  induction k with
  | zero =>
      intro w _ x hx
      exact ⟨0, by omega, by simpa using hx⟩
  | succ k ih =>
      -- (1) the induction hypothesis at `w ^ 2` gives `x ^ 2 = (w ^ 2) ^ t`
      intro w hw x hx
      have hstep : orderExactly (w ^ 2) (2 ^ k) := hw.pow_two
      have e : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.mul_comm, Nat.pow_succ]
      have hx2 : (x ^ 2) ^ 2 ^ k = 1 := by rw [← pow_mul, e]; exact hx
      obtain ⟨t, ht, hxt⟩ := ih (w ^ 2) hstep (x ^ 2) hx2
      -- (2) `x / w ^ t` squares to 1
      have hx0 : x ≠ 0 := by
        intro hd
        rw [hd, zero_pow (Nat.ne_of_gt (twoPow_pos (k + 1)))] at hx
        exact zero_ne_one hx
      have hwt : w ^ t ≠ 0 := pow_ne_zero t hw.ne_zero
      have hkey : (w ^ t) ^ 2 = x ^ 2 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, hxt]
      have hz : (x * (w ^ t)⁻¹) ^ 2 = 1 := by
        calc (x * (w ^ t)⁻¹) ^ 2 = x ^ 2 * ((w ^ t)⁻¹) ^ 2 := mul_pow _ _ _
          _ = x ^ 2 * ((w ^ t) ^ 2)⁻¹ := by rw [inv_pow]
          _ = x ^ 2 * (x ^ 2)⁻¹ := by rw [hkey]
          _ = 1 := by simp [hx0]
      -- (3) it is 1: `x = w ^ t`
      rcases eq_one_or_neg_one_of_sq_eq_one hz with hz1 | hzm
      · refine ⟨t, by omega, ?_⟩
        calc x = x * ((w ^ t)⁻¹ * w ^ t) := by simp [hwt]
          _ = (x * (w ^ t)⁻¹) * w ^ t := by rw [mul_assoc]
          _ = 1 * w ^ t := by rw [hz1]
          _ = w ^ t := one_mul _
      -- (4) it is -1: `w ^ 2 ^ k = -1`, so `x = w ^ (2 ^ k + t)`
      · have hminus : w ^ 2 ^ k = -1 := by
          have hsq : (w ^ 2 ^ k) ^ 2 = 1 := by
            rw [← pow_mul, Nat.mul_comm, e]; exact hw.pow_eq_one
          have hne : w ^ 2 ^ k ≠ 1 :=
            hw.pow_ne_one (twoPow_pos k) (by
              have : 2 ^ k < 2 ^ (k + 1) := by
                rw [Nat.pow_succ]; omega
              omega)
          rcases eq_one_or_neg_one_of_sq_eq_one hsq with hq | hq
          · exact absurd hq hne
          · exact hq
        refine ⟨2 ^ k + t, by omega, ?_⟩
        have hx' : x = -(w ^ t) := by
          calc x = x * ((w ^ t)⁻¹ * w ^ t) := by simp [hwt]
            _ = (x * (w ^ t)⁻¹) * w ^ t := by rw [mul_assoc]
            _ = -1 * w ^ t := by rw [hzm]
            _ = -(w ^ t) := by rw [neg_one_mul]
        calc x = -(w ^ t) := hx'
          _ = (-1 : F) * w ^ t := by rw [neg_one_mul]
          _ = w ^ 2 ^ k * w ^ t := by rw [hminus]
          _ = w ^ (2 ^ k + t) := (pow_add w _ _).symm

/-- The vanishing criterion, both directions: for a generator of order exactly `2^k`, the
    `2^k`-th roots of unity are exactly the powers `omega^i` with `i < 2^k`. Every vanishing
    argument uses this: `x^n ≠ 1` rules out `x = omega^i` only if the powers exhaust the
    roots.

    Proved by induction on `k` through the unique element of order 2, so it needs no
    polynomial root counting: `x^(2^(k+1)) = 1` gives `x^2 = (omega^2)^t` by the induction
    hypothesis, so `x / omega^t` squares to 1 and is therefore ±1, and `omega^(2^k)` is -1. -/
theorem zH_vanishes_iff {F : Type} [Field F] {w : F} {k : ℕ}
    (h : orderExactly w (2 ^ k)) {x : F} :
    x ^ 2 ^ k = 1 ↔ ∃ i : ℕ, i < 2 ^ k ∧ x = w ^ i :=
  ⟨fun hx => twoPow_roots_are_powers k w h x hx,
   fun ⟨i, _, heq⟩ => by rw [heq, ← pow_mul]; exact h.pow_eq_one_iff.2 ⟨i, Nat.mul_comm i _⟩⟩

/-- With a generator of order exactly `n = 2^k`, "x is not a root of the vanishing
    polynomial" and "x is not a domain point" are the same statement. Without exactness the
    left side is strictly weaker: with `omega := 1` it rules out only `x = 1`. -/
theorem xNotRoot_iff {F : Type} [Field F] {w : F} {k : ℕ} (h : orderExactly w (2 ^ k))
    {x : F} : x ^ 2 ^ k ≠ 1 ↔ ∀ i : ℕ, i < 2 ^ k → x ≠ w ^ i := by
  constructor
  · intro hx i hi heq
    exact hx (by rw [heq, ← pow_mul]; exact h.pow_eq_one_iff.2 ⟨i, Nat.mul_comm i _⟩)
  · intro hne hx
    obtain ⟨i, hi, heq⟩ := (zH_vanishes_iff (w := w) h).mp hx
    exact hne i hi heq
/-! ### Known-answer checks: the witnesses and the counterexamples, as computations

    The theorems above are the proofs; the Booleans below restate their content as
    computations, checked by the `#guard`s when the file is compiled: the build fails if one
    is `false`. -/

/-- The two-adicity of `Fr r` and the exhibit that depends on it, as a computation:
    `r - 1 = 2^32 * odd`, the primitive root squares to 1 at `2^32` and to -1 at `2^31`,
    the order-3 element cubes to 1, the order-4 element has fourth power 1 and square
    not 1, and the two literal inverses are inverses. -/
def twoAdicityKats_ok : Bool :=
  (r - 1 == 2 ^ 32 * rOddPart) && (rOddPart % 2 == 1) &&
    ((frRootOfUnity : Fr r) ^ 2 ^ 32 == 1) &&
    ((frRootOfUnity : Fr r) ^ 2 ^ 31 == -1) &&
    ((frRootOfUnity : Fr r) ^ 2 ^ 31 != 1) &&
    ((frZeta : Fr r) ^ 3 == 1) && (frZeta != (1 : Fr r)) &&
    ((frOmega4 : Fr r) ^ 4 == 1) && ((frOmega4 : Fr r) ^ 2 != 1) &&
    (frOmega4Inv * frOmega4 == (1 : Fr r)) && (frInv4 * (4 : Fr r) == 1) &&
    ((r - 1) % 2 ^ 32 == 0) && ((r - 1) % 2 ^ 33 != 0)

#guard twoAdicityKats_ok
/-- Every legitimate `k` is attained and none above: for each `k` in 0..32 the two-level
    squaring `frRootOfUnity ^ 2^(32-k)` has order exactly `2^k` (top power 1, previous
    power not 1, and its first `min(2^k, 8)` powers distinct), and `2^33` does not divide
    `r - 1`. -/
def kRangeKats_ok : Bool :=
  ((List.range 33).all fun k =>
    -- distinctness of the first min(2^k, 8) powers is what exactness buys
    let e : Fr r := frRootOfUnity ^ 2 ^ (32 - k)
    (e ^ 2 ^ k == 1) && (k == 0 || e ^ 2 ^ (k - 1) != 1) &&
      ((r - 1) % 2 ^ k == 0) &&
      ((List.range (min (2 ^ k) 8)).all fun i =>
        (List.range (min (2 ^ k) 8)).all fun j => i == j || (e ^ i != e ^ j))) &&
    ((r - 1) % 2 ^ 33 != 0)

#guard kRangeKats_ok
/-- The degenerate domain, computed: `omega := 1` passes every check of the shape
    `omega ^ n = 1` and passes `omegaInv * omega = 1`, so those checks alone accept a domain
    that is not a domain; exactness rejects it (`1^2 = 1`). `barycentricWeight := 4` fails
    `4 * 4 = 1` for a size-4 domain. -/
def placeholderVacuityKats_ok : Bool :=
  ((1 : Fr r) ^ 4 == 1) && ((1 : Fr r) ^ 2 == 1) &&
    ((1 : Fr r) * (1 : Fr r) == 1) &&
    -- exactness reddens the placeholder: 1^2 == 1, so its order is 1 and not 4
    ! ((1 : Fr r) ^ 2 != 1) &&
    ((4 : Fr r) * (4 : Fr r) == 16) && ((4 : Fr r) * (4 : Fr r) != 1) &&
    (frInv4 * (4 : Fr r) == 1) &&
    -- and the repaired generator is a genuine order-4 element: its square is -1
    ((frOmega4 : Fr r) ^ 2 == -1)

#guard placeholderVacuityKats_ok
/-- The small fields, computed: in `ZMod 17` the root condition holds and no element has
    order 3; `fc13` and `fc1009Real` carry both conditions; and the old `ZMod 1009`
    placeholder (`rootOfUnity := 3`, `zeta := 2`) fails both. -/
def smallFieldKats_ok : Bool :=
  ((3 : Fr 17) ^ 16 == 1) && ((3 : Fr 17) ^ 8 != 1) &&
    (Finset.univ.filter (fun z : Fr 17 => z ^ 3 == 1) == ({1} : Finset (Fr 17))) &&
    ((5 : Fr 13) ^ 4 == 1) && ((5 : Fr 13) ^ 2 != 1) &&
    ((3 : Fr 13) ^ 3 == 1) && ((3 : Fr 13) != (1 : Fr 13)) &&
    ((62 : Fr 1009) ^ 16 == 1) && ((62 : Fr 1009) ^ 8 != 1) &&
    ((374 : Fr 1009) ^ 3 == 1) && ((374 : Fr 1009) != (1 : Fr 1009)) &&
    ((3 : Fr 1009) ^ 16 != 1) && ((2 : Fr 1009) ^ 3 != 1) &&
    (16 % 3 != 0) && ((13 - 1) % 3 == 0) && ((1009 - 1) % 3 == 0)

#guard smallFieldKats_ok
/-- Which hypotheses the rotation and vanishing facts need, computed. Lines 1-2: the
    reduced-index rotation form holds even at `omega := 1` and at an element whose order
    merely divides `n`. Lines 3-4: the vanishing criterion does need exactness: 16 has order
    2 in `ZMod 17`, 13^4 = 1, and 13 is not one of 16^0..16^3. Line 5: with the order-4
    generator 13 of `ZMod 17`, the four powers are exactly the four fourth roots of unity,
    i.e. `zH_vanishes_iff` holds. -/
def draftClaimsKats_ok : Bool :=
  -- the reduced-index rotation form holds at the degenerate generator 1 and at 16, whose
  -- order 2 merely divides 4: exact order is not needed
  ((1 : Fr 17) ^ ((1 + 3) % 4) == (1 : Fr 17) ^ 1 * (1 : Fr 17) ^ 3) &&
    ((16 : Fr 17) ^ ((1 + 3) % 4) == (16 : Fr 17) ^ 1 * (16 : Fr 17) ^ 3) &&
    -- but the vanishing criterion needs exactness: 16 has order 2, 13^4 = 1, and 13 is
    -- not one of 16^0, 16^1, 16^2, 16^3 (which are just 1 and 16 twice)
    ((16 : Fr 17) ^ 2 == 1) && ((13 : Fr 17) ^ 4 == 1) &&
    ! ((13 : Fr 17) == (16 : Fr 17) ^ 0 ∨ (13 : Fr 17) == (16 : Fr 17) ^ 1 ∨
      (13 : Fr 17) == (16 : Fr 17) ^ 2 ∨ (13 : Fr 17) == (16 : Fr 17) ^ 3) &&
    -- and with the exact order-4 generator 13 the four powers are exactly the fourth
    -- roots of unity, i.e. zH_vanishes_iff holds where it just failed
    ((13 : Fr 17) ^ 2 == -1) && ((13 : Fr 17) ^ 4 == 1) &&
    (Finset.univ.filter (fun z : Fr 17 => z ^ 4 == 1) ==
      ({(1 : Fr 17), 13, (13 : Fr 17) ^ 2, (13 : Fr 17) ^ 3} : Finset (Fr 17)))

#guard draftClaimsKats_ok
/-- A degenerate size-4 domain record against a correct one, as a computation: the
    degenerate one (`omega := 1`, `barycentricWeight := 4`) satisfies `omega ^ n = 1` and
    `omegaInv * omega = 1` and fails `barycentricWeight * 4 = 1`; the correct one satisfies
    all three and also the intermediate-power test `omega ^ 2 ≠ 1`, which the degenerate one
    fails. -/
def domainRepairKats_ok : Bool :=
  let oldOmega : Fr r := 1
  let oldBary : Fr r := 4
  let newOmega : Fr r := frOmega4
  let newOmegaInv : Fr r := frOmega4Inv
  let newBary : Fr r := frInv4
  ((oldOmega ^ 4 == 1) && (oldOmega * oldOmega == 1) && (oldBary * (4 : Fr r) != 1)) &&
    ((newOmega ^ 4 == 1) && (newOmega ^ 2 != 1) &&
      (newOmegaInv * newOmega == 1) && (newBary * (4 : Fr r) == 1))

#guard domainRepairKats_ok
/-! ### What the root of unity does not settle -/

/-- Why `lIRange` returns all zeros at a domain point (`Exec/Domain.lean`, on `l_i_range`;
    Rust `domain.rs:463`: `batch_invert` leaves a zero at a zero denominator): at a point with
    `xn = 1` the factor every entry of the result is scaled by is zero. So the statement "the
    r-th entry is `if r = j then 1 else 0` at `x = omega^j`" is false of the port: it returns
    0 for every entry. The Kronecker delta is a property of the mathematical Lagrange basis,
    not of this function at the domain points, and a hypothesis `x^n ≠ 1` keeps the two apart.
    -/
theorem lIRange_common_eq_zero {F : Type} [Field F] (d : EvaluationDomain F) (x : F)
    (hx : x ^ d.n = 1) : (x ^ d.n - 1) * d.barycentricWeight = 0 := by
  rw [hx, sub_self, zero_mul]

/-- A named gap, which is not about roots of unity. The closed form of `lIRange` off the
    domain has its side conditions available (`xNotRoot_iff` says what `x^n ≠ 1` gives, and
    `orderExactly.pow_inj_on` makes the denominators distinct). What is missing is a lemma
    about `batchInvert`: `(batchInvert xs).1 = xs.map (·⁻¹)` when every entry is non-zero,
    i.e. the correctness of the Montgomery chain in `Exec/Arith.lean` (`batchInvert`), plus
    the length preservation that turns `List.zipWith` into a map. The line number in the
    string below (`Exec/Arith.lean:104`) is stale; `batchInvert` is the function meant. -/
def gap_lIRange_closed_form : String :=
  "blocker: not the root of unity (discharged in this file); the closed form needs "
    ++ "batchInvert correctness for an all-nonzero list (Exec/Arith.lean:104) and its "
    ++ "length preservation, which is a Montgomery-chain lemma and not a two-adicity one"

end Midfall.Assumptions
