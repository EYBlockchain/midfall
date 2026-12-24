/-
Counting core, part 1 (prototype): univariate statements.

Items 1, 2 and 4 of the prototype brief:

* root counting in an arbitrary finite challenge set `S`;
* random linear combination by powers of a challenge `y`;
* vanishing on the domain of `n`-th roots of unity `↔` divisibility by `X ^ n - 1`;
* the quotient step.

Every probabilistic step is stated as a COUNT of bad challenges in an arbitrary `S : Finset K`
(`S` may be a strict subset of the field: truncated challenges), never as a probability.

Self-contained: imports Mathlib only.  Compile with
`cd formal && lake env lean security-prototypes/counting-core/RootCount.lean`.
-/
import Mathlib

open Polynomial

namespace CountingCore

/-! ## Item 1: root counting over a finite set -/

section RootCount

variable {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]

/-- A non-zero polynomial `P` vanishes on at most `P.natDegree` points of any finite set `S`.
`S` is arbitrary (for example a set of truncated challenges); the claim is a count. -/
theorem card_filter_eval_eq_zero_le {P : K[X]} (hP : P ≠ 0) (S : Finset K) :
    (S.filter fun x => P.eval x = 0).card ≤ P.natDegree := by
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  rw [Finset.mem_val, Finset.mem_filter] at hx
  exact (Polynomial.mem_roots hP).2 hx.2

/-- The same with a degree bound `d` in place of `P.natDegree`: the form later statements consume.
At most `d` points of `S` are roots of a non-zero polynomial of degree at most `d`. -/
theorem card_filter_eval_eq_zero_le_of_natDegree_le {P : K[X]} (hP : P ≠ 0) {d : ℕ}
    (hd : P.natDegree ≤ d) (S : Finset K) :
    (S.filter fun x => P.eval x = 0).card ≤ d :=
  (card_filter_eval_eq_zero_le hP S).trans hd

/-- Two different polynomials `P ≠ Q` agree on at most `max P.natDegree Q.natDegree` points of
any finite set `S`. This is the form used to compare a claimed identity with the true one. -/
theorem card_filter_eval_eq_le {P Q : K[X]} (hPQ : P ≠ Q) (S : Finset K) :
    (S.filter fun x => P.eval x = Q.eval x).card ≤ max P.natDegree Q.natDegree := by
  have h := card_filter_eval_eq_zero_le (sub_ne_zero.2 hPQ) S
  have hfilter : (S.filter fun x => P.eval x = Q.eval x)
      = S.filter fun x => (P - Q).eval x = 0 := by
    apply Finset.filter_congr
    intro x _
    simp [sub_eq_zero]
  rw [hfilter]
  exact h.trans (natDegree_sub_le P Q)

/-- Two different polynomials of degree at most `d` agree on at most `d` points of `S`.
The bound `d` is the one a random-oracle argument divides by `S.card`. -/
theorem card_filter_eval_eq_le_of_natDegree_le {P Q : K[X]} (hPQ : P ≠ Q) {d : ℕ}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) (S : Finset K) :
    (S.filter fun x => P.eval x = Q.eval x).card ≤ d :=
  (card_filter_eval_eq_le hPQ S).trans (max_le hP hQ)

end RootCount

/-! ## Item 2: random combination by powers of a challenge -/

section RandomCombination

variable {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]

/-- For a non-zero vector `a` of `m + 1` field elements, at most `m` challenges `y ∈ S` make the
combination `∑ i, a i * y ^ i` vanish. Hence a non-zero identity survives all but `m` challenges. -/
theorem card_filter_sum_mul_pow_eq_zero_le {m : ℕ} {a : Fin (m + 1) → K} (ha : a ≠ 0)
    (S : Finset K) :
    (S.filter fun y => ∑ i : Fin (m + 1), a i * y ^ (i : ℕ) = 0).card ≤ m := by
  -- The polynomial whose coefficients are the entries of `a`.
  have hne : Polynomial.ofFn (m + 1) a ≠ 0 := by
    intro h
    apply ha
    funext i
    have hc := Polynomial.ofFn_coeff_eq_val_of_lt a i.2
    rw [h] at hc
    simpa using hc.symm
  have hdeg : (Polynomial.ofFn (m + 1) a).natDegree ≤ m :=
    Nat.lt_succ_iff.1 (Polynomial.ofFn_natDegree_lt (Nat.succ_le_succ (Nat.zero_le m)) a)
  have heval : ∀ y : K,
      (Polynomial.ofFn (m + 1) a).eval y = ∑ i : Fin (m + 1), a i * y ^ (i : ℕ) := by
    intro y
    rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
    simp [Polynomial.eval_monomial]
  have h := card_filter_eval_eq_zero_le_of_natDegree_le hne hdeg S
  simpa [heval] using h

/-- The same with the powers in the opposite order, `∑ i, a i * y ^ (m - i)`, which is what a
Horner evaluation `(((a 0) * y + a 1) * y + ...) + a m` computes. At most `m` bad challenges. -/
theorem card_filter_sum_mul_pow_rev_eq_zero_le {m : ℕ} {a : Fin (m + 1) → K} (ha : a ≠ 0)
    (S : Finset K) :
    (S.filter fun y => ∑ i : Fin (m + 1), a i * y ^ (m - (i : ℕ)) = 0).card ≤ m := by
  have ha' : (fun i : Fin (m + 1) => a (Fin.rev i)) ≠ 0 := by
    intro h
    apply ha
    funext i
    have := congrFun h (Fin.rev i)
    simpa using this
  have h := card_filter_sum_mul_pow_eq_zero_le ha' S
  have hsum : ∀ y : K, ∑ i : Fin (m + 1), a (Fin.rev i) * y ^ (i : ℕ)
      = ∑ i : Fin (m + 1), a i * y ^ (m - (i : ℕ)) := by
    intro y
    rw [← Equiv.sum_comp Fin.revPerm]
    apply Finset.sum_congr rfl
    intro i _
    simp [Fin.revPerm_apply, Fin.val_rev]
  simpa [hsum] using h

/-- Verifier form, pointwise: if some identity `E i` does not vanish at some point of the finite
domain `D`, at most `m` challenges `y ∈ S` make the `y`-combination vanish on all of `D`.
(The decidability instance of the event is a parameter, so that any instance in use unifies.) -/
theorem card_filter_combination_vanishes_on_le {m : ℕ} (E : Fin (m + 1) → K[X]) (D : Finset K)
    [DecidablePred fun y : K => ∀ x ∈ D, ∑ i : Fin (m + 1), (E i).eval x * y ^ (i : ℕ) = 0]
    (hE : ∃ i, ∃ x ∈ D, (E i).eval x ≠ 0) (S : Finset K) :
    (S.filter fun y => ∀ x ∈ D, ∑ i : Fin (m + 1), (E i).eval x * y ^ (i : ℕ) = 0).card ≤ m := by
  obtain ⟨i, x, hx, hne⟩ := hE
  have ha : (fun j : Fin (m + 1) => (E j).eval x) ≠ 0 := fun h => hne (congrFun h i)
  refine le_trans (Finset.card_le_card ?_) (card_filter_sum_mul_pow_eq_zero_le ha S)
  intro y hy
  rw [Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, hy.2 x hx⟩

end RandomCombination

/-! ## Item 4: vanishing on the domain and the quotient step -/

section Vanishing

variable {K : Type*} [Field K]

/-- For `ω` a primitive `n`-th root of unity (`0 < n`), a polynomial vanishes at every `ω ^ i`,
`i < n`, if and only if `X ^ n - 1` divides it. This links "holds on every row" to a quotient. -/
theorem forall_eval_pow_eq_zero_iff_X_pow_sub_one_dvd {ω : K} {n : ℕ}
    (hω : IsPrimitiveRoot ω n) (hn : 0 < n) (P : K[X]) :
    (∀ i < n, P.eval (ω ^ i) = 0) ↔ (X ^ n - 1 : K[X]) ∣ P := by
  have hprod : (X ^ n - 1 : K[X]) = ∏ i ∈ Finset.range n, (X - C (ω ^ i)) := by
    have h := X_pow_sub_C_eq_prod hω hn (one_pow n : (1 : K) ^ n = 1)
    simpa using h
  constructor
  · intro h
    rw [hprod]
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      rw [isUnit_iff_ne_zero, sub_ne_zero]
      intro heq
      exact hij (hω.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) heq)
    · intro i hi
      exact Polynomial.dvd_iff_isRoot.2 (h i (Finset.mem_range.1 hi))
  · rintro ⟨Q, rfl⟩ i _
    have h1 : (ω ^ i) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    simp [h1]

variable [DecidableEq K]

/-- Quotient step: if `P = Q * (X ^ n - 1)` fails as polynomials, with `P.natDegree ≤ dP` and
`Q.natDegree ≤ dQ`, at most `max dP (dQ + n)` points `x ∈ S` satisfy the evaluated identity. -/
theorem card_filter_quotient_identity_le {n dP dQ : ℕ} {P Q : K[X]}
    (hne : P ≠ Q * (X ^ n - 1)) (hP : P.natDegree ≤ dP) (hQ : Q.natDegree ≤ dQ) (S : Finset K) :
    (S.filter fun x => P.eval x = Q.eval x * (x ^ n - 1)).card ≤ max dP (dQ + n) := by
  have hdeg : (Q * (X ^ n - 1 : K[X])).natDegree ≤ dQ + n := by
    refine le_trans natDegree_mul_le (Nat.add_le_add hQ ?_)
    have h := natDegree_X_pow_sub_C (R := K) (n := n) (1 : K)
    simp only [map_one] at h
    exact h.le
  have h := card_filter_eval_eq_le hne S
  have hfilter : (S.filter fun x => P.eval x = Q.eval x * (x ^ n - 1))
      = S.filter fun x => P.eval x = (Q * (X ^ n - 1 : K[X])).eval x := by
    apply Finset.filter_congr
    intro x _
    simp
  rw [hfilter]
  exact h.trans (max_le_max hP hdeg)

/-- Quotient step for an identity that fails on the domain: if `P` does not vanish at some
`ω ^ i`, then whatever `Q` the prover sends, at most `max dP (dQ + n)` points of `S` pass. -/
theorem card_filter_quotient_identity_le_of_not_vanishing {ω : K} {n dP dQ : ℕ}
    (hω : IsPrimitiveRoot ω n) (hn : 0 < n) {P : K[X]} (Q : K[X])
    (hbad : ∃ i < n, P.eval (ω ^ i) ≠ 0) (hP : P.natDegree ≤ dP) (hQ : Q.natDegree ≤ dQ)
    (S : Finset K) :
    (S.filter fun x => P.eval x = Q.eval x * (x ^ n - 1)).card ≤ max dP (dQ + n) := by
  apply card_filter_quotient_identity_le _ hP hQ S
  intro h
  obtain ⟨i, hi, hne⟩ := hbad
  have hdvd : (X ^ n - 1 : K[X]) ∣ P := ⟨Q, by rw [h, mul_comm]⟩
  exact hne ((forall_eval_pow_eq_zero_iff_X_pow_sub_one_dvd hω hn P).2 hdvd i hi)

/-- Verifier form of the random combination, as divisibility: if `X ^ n - 1` does not divide
some `E i`, at most `m` challenges `y ∈ S` make it divide the combination `∑ i, C (y ^ i) * E i`.
(Divisibility is not decidable by computation: the instance is a parameter, classical in use.) -/
theorem card_filter_X_pow_sub_one_dvd_combination_le {ω : K} {n m : ℕ}
    (hω : IsPrimitiveRoot ω n) (hn : 0 < n) (E : Fin (m + 1) → K[X])
    [DecidablePred fun y : K =>
      (X ^ n - 1 : K[X]) ∣ ∑ i : Fin (m + 1), C (y ^ (i : ℕ)) * E i]
    (hE : ∃ i, ¬ (X ^ n - 1 : K[X]) ∣ E i) (S : Finset K) :
    (S.filter fun y => (X ^ n - 1 : K[X]) ∣ ∑ i : Fin (m + 1), C (y ^ (i : ℕ)) * E i).card
      ≤ m := by
  obtain ⟨i, hi⟩ := hE
  -- A row of the domain on which `E i` does not vanish.
  have hrow : ∃ k < n, (E i).eval (ω ^ k) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hi ((forall_eval_pow_eq_zero_iff_X_pow_sub_one_dvd hω hn (E i)).1 hcon)
  obtain ⟨k, hk, hne⟩ := hrow
  have ha : (fun j : Fin (m + 1) => (E j).eval (ω ^ k)) ≠ 0 := fun h => hne (congrFun h i)
  refine le_trans (Finset.card_le_card ?_) (card_filter_sum_mul_pow_eq_zero_le ha S)
  intro y hy
  rw [Finset.mem_filter] at hy ⊢
  refine ⟨hy.1, ?_⟩
  have h0 := (forall_eval_pow_eq_zero_iff_X_pow_sub_one_dvd hω hn _).2 hy.2 k hk
  rw [Polynomial.eval_finsetSum] at h0
  rw [← h0]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_comm]

end Vanishing

/-! ## Examples at `ZMod 17`, with `ω = 4` a primitive 4th root of unity -/

section Examples

instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- `4` is a primitive `4`-th root of unity in `ZMod 17` (`4 ^ 2 = 16 = -1`). -/
theorem isPrimitiveRoot_four : IsPrimitiveRoot (4 : ZMod 17) 4 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide)
  intro l hl0 hl4
  interval_cases l <;> decide

/-- Item 1 is not vacuous and is tight: `X ^ 2 - 1 ≠ 0` has degree `2`, and exactly `2` of the
`17` points of the whole field are roots. -/
example : ((Finset.univ : Finset (ZMod 17)).filter
    fun x => (X ^ 2 - 1 : (ZMod 17)[X]).eval x = 0).card ≤ 2 := by
  have hne : (X ^ 2 - 1 : (ZMod 17)[X]) ≠ 0 := by
    have h := Polynomial.X_pow_sub_C_ne_zero (R := ZMod 17) (n := 2) (by norm_num) 1
    simpa using h
  have hdeg : (X ^ 2 - 1 : (ZMod 17)[X]).natDegree ≤ 2 := by
    have h := natDegree_X_pow_sub_C (R := ZMod 17) (n := 2) (1 : ZMod 17)
    simp only [map_one] at h
    exact h.le
  exact card_filter_eval_eq_zero_le_of_natDegree_le hne hdeg _

/-- The count in the previous example is exactly `2`: the bound of item 1 is attained. -/
example : ((Finset.univ : Finset (ZMod 17)).filter fun x => x ^ 2 - 1 = 0).card = 2 := by
  decide

/-- Item 2 is not vacuous: `a = (1, 16, 0)`, that is `1 - y`, with `m = 2`; the bound is `2` and
the true count over the whole field is `1` (only `y = 1`), far below `17`. -/
example : ((Finset.univ : Finset (ZMod 17)).filter
    fun y => ∑ i : Fin 3, (![1, 16, 0] : Fin 3 → ZMod 17) i * y ^ (i : ℕ) = 0).card ≤ 2 := by
  apply card_filter_sum_mul_pow_eq_zero_le
  intro h
  have := congrFun h 0
  simp at this

/-- The true count for the previous example. -/
example : ((Finset.univ : Finset (ZMod 17)).filter
    fun y => ∑ i : Fin 3, (![1, 16, 0] : Fin 3 → ZMod 17) i * y ^ (i : ℕ) = 0).card = 1 := by
  decide

/-- Item 4, both directions at `n = 4`, `ω = 4`: `X ^ 4 - 1` vanishes on the domain `{1, 4, 16, 13}`,
and `X - 1` does not (it is non-zero at `ω ^ 1 = 4`), so it is not divisible by `X ^ 4 - 1`. -/
example : ∀ i < 4, (X ^ 4 - 1 : (ZMod 17)[X]).eval ((4 : ZMod 17) ^ i) = 0 :=
  (forall_eval_pow_eq_zero_iff_X_pow_sub_one_dvd isPrimitiveRoot_four (by norm_num) _).2
    dvd_rfl

/-- `X ^ 4 - 1` does not divide `X - 1` over `ZMod 17`: `X - 1` is non-zero on the row `ω ^ 1 = 4`.
An identity that fails on the domain, used by the examples below. -/
theorem not_X_pow_four_sub_one_dvd_X_sub_one :
    ¬ (X ^ 4 - 1 : (ZMod 17)[X]) ∣ (X - 1 : (ZMod 17)[X]) := by
  intro h
  have h1 := (forall_eval_pow_eq_zero_iff_X_pow_sub_one_dvd isPrimitiveRoot_four
    (by norm_num) _).2 h 1 (by norm_num)
  simp at h1
  exact absurd h1 (by decide)

/-- Item 1, two-polynomial form, not vacuous: `X ^ 2 ≠ 1` as polynomials, so they agree on at
most `max 2 0 = 2` points of any `S` (they do agree at `1` and `16`). -/
example (S : Finset (ZMod 17)) :
    (S.filter fun x => (X ^ 2 : (ZMod 17)[X]).eval x = (1 : (ZMod 17)[X]).eval x).card ≤ 2 := by
  apply card_filter_eval_eq_le_of_natDegree_le _ (by simp) (by simp) S
  intro h
  have h0 := congrArg (fun f : (ZMod 17)[X] => f.eval 0) h
  simp at h0

/-- Item 2, verifier form on the domain `{1, 4, 16, 13}`: the identities `E = (X ^ 4 - 1, X - 1)`;
the second fails at the row `4`, so at most `m = 1` challenge `y` hides it (it is `y = 0`). -/
example (S : Finset (ZMod 17)) :
    (S.filter fun y => ∀ x ∈ ({1, 4, 16, 13} : Finset (ZMod 17)),
      ∑ i : Fin 2, ((![X ^ 4 - 1, X - 1] : Fin 2 → (ZMod 17)[X]) i).eval x * y ^ (i : ℕ)
        = 0).card ≤ 1 := by
  refine card_filter_combination_vanishes_on_le (m := 1)
    (![X ^ 4 - 1, X - 1] : Fin 2 → (ZMod 17)[X]) ({1, 4, 16, 13} : Finset (ZMod 17))
    ⟨1, 4, by decide, ?_⟩ S
  simp
  decide

open scoped Classical in
/-- Item 2, verifier form as divisibility, same identities: `X ^ 4 - 1` does not divide `X - 1`,
so at most `m = 1` challenge `y ∈ S` makes it divide the combination. -/
example (S : Finset (ZMod 17)) :
    (S.filter fun y => (X ^ 4 - 1 : (ZMod 17)[X]) ∣
      ∑ i : Fin 2, C (y ^ (i : ℕ)) * (![X ^ 4 - 1, X - 1] : Fin 2 → (ZMod 17)[X]) i).card
      ≤ 1 :=
  card_filter_X_pow_sub_one_dvd_combination_le (m := 1) isPrimitiveRoot_four (by norm_num) _
    ⟨1, by simpa using not_X_pow_four_sub_one_dvd_X_sub_one⟩ S

/-- Quotient step, not vacuous: `P = X - 1` does not vanish on the domain; against the quotient
`Q = 0` the identity `P x = Q x * (x ^ 4 - 1)` holds at no more than `max 1 (0 + 4) = 4` points. -/
example (S : Finset (ZMod 17)) :
    (S.filter fun x => (X - 1 : (ZMod 17)[X]).eval x
      = (0 : (ZMod 17)[X]).eval x * (x ^ 4 - 1)).card ≤ max 1 (0 + 4) := by
  apply card_filter_quotient_identity_le_of_not_vanishing isPrimitiveRoot_four (by norm_num) 0
    ⟨1, by norm_num, ?_⟩ ?_ (by simp) S
  · simp
    decide
  · have h := natDegree_X_sub_C (1 : ZMod 17)
    simp only [map_one] at h
    exact h.le

end Examples

end CountingCore
#print axioms CountingCore.card_filter_eval_eq_zero_le
#print axioms CountingCore.card_filter_eval_eq_zero_le_of_natDegree_le
#print axioms CountingCore.card_filter_eval_eq_le
#print axioms CountingCore.card_filter_eval_eq_le_of_natDegree_le
#print axioms CountingCore.card_filter_sum_mul_pow_eq_zero_le
#print axioms CountingCore.card_filter_sum_mul_pow_rev_eq_zero_le
#print axioms CountingCore.card_filter_combination_vanishes_on_le
#print axioms CountingCore.forall_eval_pow_eq_zero_iff_X_pow_sub_one_dvd
#print axioms CountingCore.card_filter_quotient_identity_le
#print axioms CountingCore.card_filter_quotient_identity_le_of_not_vanishing
#print axioms CountingCore.card_filter_X_pow_sub_one_dvd_combination_le
#print axioms CountingCore.isPrimitiveRoot_four
#print axioms CountingCore.not_X_pow_four_sub_one_dvd_X_sub_one
