import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic
import MidfallSecurity.Piop.Logup.Local

/-!
# Midfall.Security.Logup (Core): sums of simple fractions, as polynomials

## What this file is
The algebra under the LogUp lookup argument, with no rational function in it. A sum of fractions
`∑ k, c k / (X + a k)` is represented by its numerator over a common denominator, both polynomials.
The one fact that everything else rests on is `eval_neg_logNum`: **the numerator, evaluated at a
pole `-v`, is the total weight carried by `v` times a non-zero number.** So the weight of each
value can be read off the numerator: this is the uniqueness of a decomposition into simple
fractions, in a form that needs no field of fractions.

The proofs are those of the prototype `formal/security-prototypes/logup-core/LogUpCore.lean`
(report `docs/security/research/P3a-logup-core-lemma.md`), copied with the names changed
(`fracNum` to `logNum`, `fracDen` to `logDen`); its corollaries about `RatFunc` are left out.

## What it is for
`exists_bad_finset` turns `eval_neg_logNum_sub` into a count of bad `β`; `Sound.lean` applies that
count to the rows of a lookup.

## Where it sits
Imports Mathlib and `Local.lean` (hence Core's `AtMost`). Imported by `Sound.lean`.

## The main declarations
* `logNum I b S r c`, `logDen I b`: numerator and common denominator.
* `eval_neg_logNum`: the value of the numerator at a pole.
* `map_logNum`: away from the poles, numerator = (sum of fractions) × denominator.
* `crossPoly S a c T b m`: the identity `∑ c/(X+a) = ∑ m/(X+b)` multiplied out, as one polynomial;
  `eval_crossPoly`, `natDegree_crossPoly_le`.
* `netWeight_eq_of_crossPoly_eq_zero`: **the core**: if that polynomial is zero, every value
  carries the same total weight on both sides. Weights are arbitrary field elements.
* `eval_crossPoly_eq_zero_iff`: away from the poles, the multiplied-out identity at `β` is the
  identity between the sums of fractions at `β`.
* `exists_bad_finset`: differing weights at one value leave at most `2 * #V - 1` challenges
  (poles included) at which the two sums of fractions could agree. `Sound.lean` counts bad `β`
  with it.

## How to read it
`K` is any field. `S` and `T` are finite sets of indices (rows); `a k` and `b k` are the values of
the rows, `c k` and `m k` their weights. In the lookup argument `S` is the set of looked-up cells
with weight the selector, `T` the set of table rows with weight the multiplicity. "Pole" means a
challenge `β` with `β + a k = 0` or `β + b k = 0`. Sign convention: denominators are `X + v`, as in
the verifier (`f + β`, `t + β`), not `X - v`.

## What it does not do
No characteristic hypothesis and no selector here (they enter in `Sound.lean`); no statement about
rational functions; nothing about rows, helpers or the running sum.
-/

set_option autoImplicit false

open Polynomial Finset

namespace Midfall.Security.Logup

variable {K : Type*} [Field K] [DecidableEq K]
variable {ι κ α α' : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq α']

/-! ## 1. Numerators and denominators -/

/-- **Numerator of `∑ k ∈ S, c k / (X + b (r k))` over the common denominator
    `∏ i ∈ I, (X + b i)`**: term `k` keeps every linear factor of the index set `I` except the
    factor number `r k`.

    Two uses. With `I = V` a set of values, `b = id` and `r = a`, equal values are merged: one
    factor for each distinct value. With `I = S`, `b = a` and `r = id`, there is one factor for
    each row, repetitions kept: this is the form the verifier's identities multiply out to. -/
noncomputable def logNum (I : Finset α) (b : α → K) (S : Finset ι) (r : ι → α) (c : ι → K) : K[X] :=
  ∑ k ∈ S, C (c k) * ∏ i ∈ I.erase (r k), (X + C (b i))

/-- **The common denominator `∏ i ∈ I, (X + b i)`**, a monic polynomial of degree `#I`. -/
noncomputable def logDen (I : Finset α) (b : α → K) : K[X] :=
  ∏ i ∈ I, (X + C (b i))

/-- **The common denominator is not the zero polynomial.**

    * In words: a product of factors `X + v` is never zero as a polynomial.
    * Hypotheses: none.
    * Does not say: that it has no root (it vanishes at each `-b i`).
    * Proof: a product of monic polynomials is monic (`monic_prod_of_monic`). -/
theorem logDen_ne_zero (I : Finset α) (b : α → K) : logDen I b ≠ 0 :=
  -- monic, hence non-zero
  (monic_prod_of_monic _ _ fun i _ => monic_X_add_C (b i)).ne_zero

/-- **The common denominator has degree at most the number of its factors.**

    * In words: `deg ∏ i ∈ I, (X + b i) ≤ #I`.
    * Hypotheses: none.
    * Does not say: that the degree is exactly `#I` (true, not needed).
    * Proof: `natDegree_prod_le`; each factor has degree 1. -/
theorem natDegree_logDen_le (I : Finset α) (b : α → K) : (logDen I b).natDegree ≤ #I := by
  -- the degree of a product is at most the sum of the degrees
  refine (natDegree_prod_le _ _).trans ?_
  simp

/-- **The numerator has degree at most `#I - 1`.**

    * In words: each term of the numerator is a product of `#I - 1` linear factors.
    * Hypotheses: `hr`, every removed factor `r k` is one of the factors (else a term would keep
      all `#I` factors).
    * Does not say: that the degree is reached.
    * Proof: `natDegree_sum_le_of_forall_le`, `natDegree_C_mul_le`, `natDegree_prod_le`,
      `card_erase_of_mem`. -/
theorem natDegree_logNum_le {I : Finset α} (b : α → K) {S : Finset ι} {r : ι → α} (c : ι → K)
    (hr : ∀ k ∈ S, r k ∈ I) : (logNum I b S r c).natDegree ≤ #I - 1 := by
  -- term by term
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simp [card_erase_of_mem (hr k hk)]

/-- **Reading a weight at its pole.**

    * In words: at `X = -(b i₀)` every term of the numerator that still contains the factor number
      `i₀` vanishes. What is left is the total weight of the terms whose removed factor is `i₀`,
      times the product of the differences to the other factors.
    * Hypotheses: `hi₀`, the factor `i₀` is among the factors (else nothing vanishes).
    * Does not say: that the product of differences is non-zero; it is when `b` is injective on
      `I`, as in the merged form `b = id`.
    * Proof: evaluate the sum term by term; split on `r k = i₀`; in the other case the product
      contains the factor `i₀`, which is zero at `-(b i₀)` (`prod_eq_zero`). -/
theorem eval_neg_logNum {I : Finset α} (b : α → K) (S : Finset ι) (r : ι → α) (c : ι → K)
    {i₀ : α} (hi₀ : i₀ ∈ I) :
    (logNum I b S r c).eval (-(b i₀))
      = (∑ k ∈ S with r k = i₀, c k) * ∏ i ∈ I.erase i₀, (b i - b i₀) := by
  -- term by term, by cases on whether the term removed the factor `i₀`
  rw [logNum, eval_finsetSum, sum_mul, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  split_ifs with h
  · subst h
    rw [eval_mul, eval_C, eval_prod]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    simp only [eval_add, eval_X, eval_C]
    ring
  · rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.2 ⟨Ne.symm h, hi₀⟩) (by simp), mul_zero]

/-- **From the numerator to the sum of fractions**, for any ring homomorphism `φ` from `K[X]` to a
    field that sends no linear factor to zero.

    * In words: `φ(numerator) = (sum of the fractions, read through φ) × φ(denominator)`. With `φ`
      the evaluation at `β` this is the statement away from the poles.
    * Hypotheses: `hr`, each removed factor is a factor; `hφ`, no factor is sent to zero (at a pole
      the fraction is not defined and Lean's `x / 0 = 0` would make the right side wrong).
    * Does not say: anything at a pole.
    * Proof: `mul_prod_erase` splits the removed factor off the denominator; `field_simp`. -/
theorem map_logNum {L : Type*} [Field L] (φ : K[X] →+* L) {I : Finset α} (b : α → K)
    {S : Finset ι} {r : ι → α} (c : ι → K) (hr : ∀ k ∈ S, r k ∈ I)
    (hφ : ∀ i ∈ I, φ (X + C (b i)) ≠ 0) :
    φ (logNum I b S r c)
      = (∑ k ∈ S, φ (C (c k)) / φ (X + C (b (r k)))) * φ (logDen I b) := by
  -- term by term: denominator = removed factor × the other factors
  rw [logNum, logDen, map_sum, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [map_mul, map_prod, map_prod, ← mul_prod_erase I _ (hr k hk)]
  have := hφ _ (hr k hk)
  field_simp

/-- **Two numerators of the same sum of fractions agree after cross-multiplication.**

    * In words: if term `k` removes a factor with the same value in two index sets, then
      `num × den' = num' × den`. This relates the numerator with one factor for each row to the one
      with one factor for each distinct value.
    * Hypotheses: `hr`, `hr'`, the removed factors are factors; `hb`, they have the same value.
    * Does not say: that the two numerators are equal (they have different degrees).
    * Proof: `mul_prod_erase` on both denominators, then `ring`. -/
theorem logNum_mul_logDen {I : Finset α} (b : α → K) {I' : Finset α'} (b' : α' → K)
    {S : Finset ι} {r : ι → α} {r' : ι → α'} (c : ι → K)
    (hr : ∀ k ∈ S, r k ∈ I) (hr' : ∀ k ∈ S, r' k ∈ I') (hb : ∀ k ∈ S, b (r k) = b' (r' k)) :
    logNum I b S r c * logDen I' b' = logNum I' b' S r' c * logDen I b := by
  -- term by term
  simp only [logNum, logDen, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_prod_erase I' _ (hr' k hk), ← mul_prod_erase I _ (hr k hk), hb k hk]
  ring

/-! ## 2. The multiplied-out identity as one polynomial, and the core lemma -/

/-- **The LogUp identity as one polynomial, fully multiplied out: no division, no merging.**
    `crossPoly S a c T b m` is `(∑ c k / (X + a k) - ∑ m k / (X + b k))` times the product of all
    the `#S + #T` denominators. Its value at `β` is `eval_crossPoly`. -/
noncomputable def crossPoly (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K) : K[X] :=
  logNum S a S id c * logDen T b - logNum T b T id m * logDen S a

/-- **The value of the multiplied-out polynomial at a challenge `β`.**

    * In words: it is the left side minus the right side of the multiplied-out identity. No inverse
      appears, so the formula holds at every `β`, poles included.
    * Hypotheses: none.
    * Does not say: that this value is the difference of the two sums of fractions (that is
      `eval_crossPoly_eq_zero_iff`, away from the poles only).
    * Proof: unfold and `simp` with the evaluation lemmas. -/
theorem eval_crossPoly (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K) (β : K) :
    (crossPoly S a c T b m).eval β
      = (∑ k ∈ S, c k * ∏ k' ∈ S.erase k, (β + a k')) * ∏ i ∈ T, (β + b i)
        - (∑ i ∈ T, m i * ∏ i' ∈ T.erase i, (β + b i')) * ∏ k ∈ S, (β + a k) := by
  -- evaluation commutes with sums and products
  simp [crossPoly, logNum, logDen, eval_finsetSum, eval_prod]

/-- **One half of the multiplied-out polynomial has degree at most `#S + #T - 1`.**

    * In words: numerator of one side times denominator of the other.
    * Hypotheses: none (if `S` is empty the numerator is zero).
    * Does not say: more than the bound.
    * Proof: `natDegree_mul_le`, `natDegree_logNum_le`, `natDegree_logDen_le`. -/
theorem natDegree_logNum_mul_logDen_le (S : Finset ι) (a c : ι → K) (T : Finset κ) (b : κ → K) :
    (logNum S a S id c * logDen T b).natDegree ≤ #S + #T - 1 := by
  -- the empty case apart, degrees add
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [logNum]
  · have h1 := natDegree_logNum_le a c (I := S) (S := S) (r := id) (fun k hk => hk)
    have h2 := natDegree_logDen_le T b
    have h3 := natDegree_mul_le (p := logNum S a S id c) (q := logDen T b)
    have := hS.card_pos
    omega

/-- **The multiplied-out polynomial has degree at most `#S + #T - 1`.**

    * In words: with `N` looked-up cells and `M` table rows, the degree is at most `N + M - 1`.
    * Hypotheses: none.
    * Does not say: that the polynomial is non-zero.
    * Proof: `natDegree_sub_le` and the lemma above, twice. -/
theorem natDegree_crossPoly_le (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K) :
    (crossPoly S a c T b m).natDegree ≤ #S + #T - 1 := by
  -- the degree of a difference is at most the larger degree
  rw [crossPoly]
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_logNum_mul_logDen_le S a c T b) ?_)
  have := natDegree_logNum_mul_logDen_le T b m S a
  omega

/-- **From one factor for each row to one factor for each distinct value.**

    * In words: the multiplied-out polynomial, times the denominator over the distinct values `V`,
      is the difference of the two merged numerators times all the row denominators.
    * Hypotheses: `ha`, `hb`, every value of a row is in `V`.
    * Does not say: anything about which of the polynomials are zero.
    * Proof: `logNum_mul_logDen` twice, then `linear_combination`. -/
theorem crossPoly_mul_logDen (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K)
    {V : Finset K} (ha : ∀ k ∈ S, a k ∈ V) (hb : ∀ k ∈ T, b k ∈ V) :
    crossPoly S a c T b m * logDen V id
      = (logNum V id S a c - logNum V id T b m) * (logDen S a * logDen T b) := by
  -- cross-multiplication on each side
  have h1 := logNum_mul_logDen (I := S) a (I' := V) id (r := id) (r' := a) c
    (fun k hk => hk) ha (fun _ _ => rfl)
  have h2 := logNum_mul_logDen (I := T) b (I' := V) id (r := id) (r' := b) m
    (fun k hk => hk) hb (fun _ _ => rfl)
  rw [crossPoly]
  linear_combination logDen T b * h1 - logDen S a * h2

/-- **The merged numerator difference at a pole.**

    * In words: at `-v` the difference of the two merged numerators is the difference of the two
      total weights of the value `v`, times the product of the differences `w - v` over the other
      values `w`, which is not zero.
    * Hypotheses: `hv`, the value `v` is one of the values.
    * Does not say: that the difference of the weights is non-zero.
    * Proof: `eval_neg_logNum` twice and `sub_mul`. -/
theorem eval_neg_logNum_sub (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K)
    {V : Finset K} {v : K} (hv : v ∈ V) :
    (logNum V id S a c - logNum V id T b m).eval (-v)
      = (∑ k ∈ S with a k = v, c k - ∑ k ∈ T with b k = v, m k) * ∏ w ∈ V.erase v, (w - v) := by
  -- the pole lemma on each numerator
  have e1 := eval_neg_logNum (I := V) id S a c hv
  have e2 := eval_neg_logNum (I := V) id T b m hv
  simp only [id_eq] at e1 e2
  rw [eval_sub, e1, e2, sub_mul]

/-- **The core lemma, weighted form: a decomposition into simple fractions is unique.**

    * In words: if the multiplied-out polynomial is the zero polynomial, then at EVERY value `v`
      the total weight carried by the left rows with value `v` equals the total weight of the right
      rows with value `v`.
    * Hypotheses: `h`, the polynomial is zero. None on the characteristic, none on the weights:
      they are arbitrary field elements.
    * Does not say: that each left row has a partner on the right. With weights that cancel
      (`1` and `-1` on the same value) the total can be zero with no partner at all; see
      `Sound.lean`, `selector_counterexample`, for the example with a selector that is not boolean.
    * Proof: let `V` be the set of all values. By `crossPoly_mul_logDen` the difference `N` of the
      merged numerators is zero (the denominators are not). For `v ∈ V`, `eval_neg_logNum_sub`
      gives `0 = (difference of weights) × (non-zero product)`. For `v ∉ V` both sums are empty. -/
theorem netWeight_eq_of_crossPoly_eq_zero {S : Finset ι} {a c : ι → K} {T : Finset κ} {b m : κ → K}
    (h : crossPoly S a c T b m = 0) (v : K) :
    ∑ k ∈ S with a k = v, c k = ∑ k ∈ T with b k = v, m k := by
  -- the set of all values, and the two cases `v ∈ V`, `v ∉ V`
  set V : Finset K := S.image a ∪ T.image b with hV
  have ha : ∀ k ∈ S, a k ∈ V := fun k hk => mem_union_left _ (mem_image_of_mem a hk)
  have hb : ∀ k ∈ T, b k ∈ V := fun k hk => mem_union_right _ (mem_image_of_mem b hk)
  by_cases hv : v ∈ V
  · have key := crossPoly_mul_logDen S a c T b m ha hb
    rw [h, zero_mul] at key
    have hN : logNum V id S a c - logNum V id T b m = 0 :=
      (mul_eq_zero.1 key.symm).resolve_right
        (mul_ne_zero (logDen_ne_zero _ _) (logDen_ne_zero _ _))
    have hev := eval_neg_logNum_sub S a c T b m hv
    rw [hN, eval_zero] at hev
    have hprod : ∏ w ∈ V.erase v, (w - v) ≠ 0 :=
      prod_ne_zero_iff.2 fun w hw => sub_ne_zero.2 (ne_of_mem_erase hw)
    exact sub_eq_zero.1 ((mul_eq_zero.1 hev.symm).resolve_right hprod)
  · have e1 : S.filter (fun k => a k = v) = ∅ :=
      filter_eq_empty_iff.2 fun k hk hkv => hv (hkv ▸ ha k hk)
    have e2 : T.filter (fun k => b k = v) = ∅ :=
      filter_eq_empty_iff.2 fun k hk hkv => hv (hkv ▸ hb k hk)
    rw [e1, e2, sum_empty, sum_empty]

/-- **Contrapositive of the core.**

    * In words: if the two total weights differ at one value, the multiplied-out polynomial is not
      the zero polynomial; so it has at most `#S + #T - 1` roots.
    * Hypotheses: `hv`, the weights differ at `v`.
    * Does not say: where the roots are.
    * Proof: `netWeight_eq_of_crossPoly_eq_zero`. -/
theorem crossPoly_ne_zero_of_netWeight_ne {S : Finset ι} {a c : ι → K} {T : Finset κ} {b m : κ → K}
    {v : K} (hv : ∑ k ∈ S with a k = v, c k ≠ ∑ k ∈ T with b k = v, m k) :
    crossPoly S a c T b m ≠ 0 :=
  -- by contraposition
  fun h => hv (netWeight_eq_of_crossPoly_eq_zero h v)

/-- **A non-zero multiplied-out polynomial vanishes at no more than `#S + #T - 1` challenges.**

    * In words: the multiplied-out identity holds for at most `N + M - 1` values of `β`. A pole
      needs no separate treatment here: the polynomial is defined there, and a pole is counted
      exactly when the polynomial vanishes at it.
    * Hypotheses: `h0`, the polynomial is not zero.
    * Does not say: that these challenges are the only ones that help a cheating prover of the
      row-by-row protocol: there the poles help too, see `Sound.lean`.
    * Proof: the roots form a `Finset` of at most `natDegree` elements (`card_roots'`), and
      `natDegree_crossPoly_le`. -/
theorem atMost_eval_crossPoly_eq_zero {S : Finset ι} {a c : ι → K} {T : Finset κ} {b m : κ → K}
    (h0 : crossPoly S a c T b m ≠ 0) :
    AtMost {β : K | (crossPoly S a c T b m).eval β = 0} (#S + #T - 1) := by
  -- the bad set is inside the finite set of roots
  refine AtMost.of_subset_finset (crossPoly S a c T b m).roots.toFinset (fun β hβ => ?_) ?_
  · exact Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((mem_roots h0).2 hβ))
  · exact (Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (natDegree_crossPoly_le S a c T b m))

/-- **Away from the poles, the multiplied-out identity is the identity between the sums of
    fractions.**

    * In words: if `β` is no pole, the multiplied-out polynomial vanishes at `β` exactly when
      `∑ c k / (β + a k) = ∑ m k / (β + b k)`.
    * Hypotheses: `ha`, `hb`, no denominator vanishes at `β`. At a pole Lean's `x / 0 = 0` would
      make the right side meaningless; this is why every count is about the multiplied-out form.
    * Does not say: anything at a pole.
    * Proof: `map_logNum` on each side with `φ` the evaluation at `β`. -/
theorem eval_crossPoly_eq_zero_iff (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K)
    {β : K} (ha : ∀ k ∈ S, β + a k ≠ 0) (hb : ∀ k ∈ T, β + b k ≠ 0) :
    (crossPoly S a c T b m).eval β = 0 ↔
      ∑ k ∈ S, c k / (β + a k) = ∑ k ∈ T, m k / (β + b k) := by
  -- the two denominators are non-zero at `β`; factor them out
  have ha' : ∀ k ∈ S, evalRingHom β (X + C (a k)) ≠ 0 := by simpa using ha
  have hb' : ∀ k ∈ T, evalRingHom β (X + C (b k)) ≠ 0 := by simpa using hb
  have h1 : evalRingHom β (logDen S a) ≠ 0 := by
    rw [logDen, map_prod]; exact prod_ne_zero_iff.2 ha'
  have h2 : evalRingHom β (logDen T b) ≠ 0 := by
    rw [logDen, map_prod]; exact prod_ne_zero_iff.2 hb'
  have e : evalRingHom β (crossPoly S a c T b m)
      = (∑ k ∈ S, evalRingHom β (C (c k)) / evalRingHom β (X + C (a k))
          - ∑ k ∈ T, evalRingHom β (C (m k)) / evalRingHom β (X + C (b k)))
          * (evalRingHom β (logDen S a) * evalRingHom β (logDen T b)) := by
    rw [crossPoly, map_sub, map_mul, map_mul,
      map_logNum (evalRingHom β) a c (r := id) (fun k hk => hk) ha',
      map_logNum (evalRingHom β) b m (r := id) (fun k hk => hk) hb']
    simp only [id_eq]
    ring
  have e' : (crossPoly S a c T b m).eval β = 0 ↔
      ∑ k ∈ S, evalRingHom β (C (c k)) / evalRingHom β (X + C (a k))
        = ∑ k ∈ T, evalRingHom β (C (m k)) / evalRingHom β (X + C (b k)) := by
    rw [← coe_evalRingHom, e, mul_eq_zero, sub_eq_zero]
    exact or_iff_left (mul_ne_zero h1 h2)
  simpa using e'

/-! ## 3. The count with every pole declared bad -/

/-- **A finite set of bad challenges, poles included, outside of which the two sums of fractions
    differ.**

    * In words: if the total weights at one value `v` differ, there is a set `Bad` of at most
      `2 * #V - 1` challenges, `V` the distinct values of both sides, such that every `β` outside
      `Bad` is a pole of no row of either side and makes `∑ c k / (β + a k)` different from
      `∑ m k / (β + b k)`. The `#V` poles are declared bad wholesale; the other `#V - 1` are the
      roots of the merged numerator.
    * Hypotheses: `hv`, the weights differ at `v`. None on the characteristic or on the weights.
    * Does not say: that every element of `Bad` is bad; nor anything when the weights agree at
      every value.
    * Proof: the difference `N` of the merged numerators (one factor for each distinct value) is
      non-zero at `-v` (`eval_neg_logNum_sub`; the product of the differences to the other values
      is non-zero), so `N ≠ 0`, of degree at most `#V - 1`. `Bad` is the negated values together
      with the roots of `N`. Outside `Bad` no factor vanishes, so by `map_logNum` the two sums
      times the common denominator are the two merged numerators; equal sums would make `β` a
      root of `N`. (Prototype `LogUpCore.exists_bad_finset`, names changed.) -/
theorem exists_bad_finset (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K) (v : K)
    (hv : ∑ k ∈ S with a k = v, c k ≠ ∑ k ∈ T with b k = v, m k) :
    ∃ Bad : Finset K, #Bad ≤ 2 * #(S.image a ∪ T.image b) - 1 ∧
      ∀ β ∉ Bad, (∀ k ∈ S, β + a k ≠ 0) ∧ (∀ k ∈ T, β + b k ≠ 0) ∧
        ∑ k ∈ S, c k / (β + a k) ≠ ∑ k ∈ T, m k / (β + b k) := by
  -- the distinct values `V`, and `v ∈ V` (otherwise both weights are empty sums)
  set V : Finset K := S.image a ∪ T.image b with hV
  have ha : ∀ k ∈ S, a k ∈ V := fun k hk => mem_union_left _ (mem_image_of_mem a hk)
  have hb : ∀ k ∈ T, b k ∈ V := fun k hk => mem_union_right _ (mem_image_of_mem b hk)
  have hvV : v ∈ V := by
    by_contra hnot
    refine hv ?_
    have e1 : S.filter (fun k => a k = v) = ∅ :=
      filter_eq_empty_iff.2 fun k hk hkv => hnot (hkv ▸ ha k hk)
    have e2 : T.filter (fun k => b k = v) = ∅ :=
      filter_eq_empty_iff.2 fun k hk hkv => hnot (hkv ▸ hb k hk)
    rw [e1, e2, sum_empty, sum_empty]
  -- the merged numerator difference: non-zero at `-v`, of degree `≤ #V - 1`
  set N : K[X] := logNum V id S a c - logNum V id T b m with hN
  have hNv : N.eval (-v) ≠ 0 := by
    rw [hN, eval_neg_logNum_sub S a c T b m hvV]
    exact mul_ne_zero (sub_ne_zero.2 hv)
      (prod_ne_zero_iff.2 fun w hw => sub_ne_zero.2 (ne_of_mem_erase hw))
  have hN0 : N ≠ 0 := fun h => hNv (by rw [h, eval_zero])
  have hdeg : N.natDegree ≤ #V - 1 :=
    (natDegree_sub_le _ _).trans
      (max_le (natDegree_logNum_le id c ha) (natDegree_logNum_le id m hb))
  have hVpos : 0 < #V := card_pos.2 ⟨v, hvV⟩
  -- `Bad` = the poles and the roots of `N`
  refine ⟨V.image (fun w => -w) ∪ N.roots.toFinset, ?_, fun β hβ => ?_⟩
  · have h1 : #(V.image (fun w => -w) ∪ N.roots.toFinset)
        ≤ #(V.image fun w => -w) + #N.roots.toFinset := card_union_le _ _
    have h2 : #(V.image fun w => -w) ≤ #V := card_image_le
    have h3 : #N.roots.toFinset ≤ N.natDegree :=
      (Multiset.toFinset_card_le _).trans (card_roots' N)
    omega
  · have hpole : ∀ w ∈ V, β + w ≠ 0 := fun w hw h0 =>
      hβ (mem_union_left _ (mem_image.2 ⟨w, hw, by linear_combination -h0⟩))
    refine ⟨fun k hk => hpole _ (ha k hk), fun k hk => hpole _ (hb k hk), fun heq => ?_⟩
    have hφ : ∀ w ∈ V, evalRingHom β (X + C (id w)) ≠ 0 := by simpa using hpole
    have e1 := map_logNum (evalRingHom β) id c ha hφ
    have e2 := map_logNum (evalRingHom β) id m hb hφ
    have : N.eval β = 0 := by
      have e3 : N.eval β
          = evalRingHom β (logNum V id S a c) - evalRingHom β (logNum V id T b m) := by
        simp [hN]
      rw [e3, e1, e2, ← sub_mul]
      simp only [coe_evalRingHom, eval_C, eval_add, eval_X, id_eq]
      rw [heq, sub_self, zero_mul]
    exact hβ (mem_union_right _ (Multiset.mem_toFinset.2 ((mem_roots hN0).2 this)))

end Midfall.Security.Logup
