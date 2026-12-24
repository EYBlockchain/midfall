/-
PROTOTYPE P3a: the algebraic core of the LogUp lookup argument
(Haböck, ePrint 2022/1530, the lemma on fractional decompositions and the set-inclusion lemma).

Everything is stated over an arbitrary field `K`; multiplicities and selector values are arbitrary
FIELD elements.  The proofs never form a rational function: the core is "evaluate the numerator at a
pole".  The `RatFunc` statements at the end of each section are corollaries through one bridge lemma.

Compile:  cd formal && lake env lean security-prototypes/logup-core/LogUpCore.lean
-/
import Mathlib

open Polynomial Finset

set_option linter.unusedSectionVars false

namespace LogUpCore

variable {K : Type*} [Field K] [DecidableEq K]
variable {ι κ α α' : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq α']

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ## 0. Numerators and denominators of sums of simple fractions -/

/-- Numerator of `∑ k ∈ S, c k / (X + b (r k))` over the common denominator `∏ i ∈ I, (X + b i)`:
term `k` keeps every linear factor of the index set `I` except the factor number `r k`.
Two uses: `I = V` a set of values, `b = id`, `r = a` (equal values merged), and `I = S`, `b = a`,
`r = id` (one factor per row, repetitions kept). -/
noncomputable def fracNum (I : Finset α) (b : α → K) (S : Finset ι) (r : ι → α) (c : ι → K) : K[X] :=
  ∑ k ∈ S, C (c k) * ∏ i ∈ I.erase (r k), (X + C (b i))

/-- The common denominator `∏ i ∈ I, (X + b i)`.
It is a monic polynomial of degree `#I`, so it is never the zero polynomial. -/
noncomputable def fracDen (I : Finset α) (b : α → K) : K[X] :=
  ∏ i ∈ I, (X + C (b i))

/-- The common denominator is not the zero polynomial.
(It is a product of monic linear factors.) -/
theorem fracDen_ne_zero (I : Finset α) (b : α → K) : fracDen I b ≠ 0 :=
  (monic_prod_of_monic _ _ fun i _ => monic_X_add_C (b i)).ne_zero

/-- The common denominator has degree at most the number of its factors.
(It is exactly `#I`; only the upper bound is used.) -/
theorem natDegree_fracDen_le (I : Finset α) (b : α → K) : (fracDen I b).natDegree ≤ #I := by
  refine (natDegree_prod_le _ _).trans ?_
  simp

/-- The numerator has degree at most `#I - 1`: each term is a product of `#I - 1` linear factors.
Needs that every removed factor `r k` really is one of the factors. -/
theorem natDegree_fracNum_le {I : Finset α} (b : α → K) {S : Finset ι} {r : ι → α} (c : ι → K)
    (hr : ∀ k ∈ S, r k ∈ I) : (fracNum I b S r c).natDegree ≤ #I - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simp [card_erase_of_mem (hr k hk)]

/-- **Reading a coefficient at its pole.**  At `X = -(b i₀)` every term that still contains the
factor number `i₀` vanishes; what is left is the total weight of the terms whose removed factor is
`i₀`, times the product of the differences to the other factors. -/
theorem eval_neg_fracNum {I : Finset α} (b : α → K) (S : Finset ι) (r : ι → α) (c : ι → K)
    {i₀ : α} (hi₀ : i₀ ∈ I) :
    (fracNum I b S r c).eval (-(b i₀))
      = (∑ k ∈ S with r k = i₀, c k) * ∏ i ∈ I.erase i₀, (b i - b i₀) := by
  rw [fracNum, eval_finsetSum, sum_mul, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  split_ifs with h
  · subst h
    rw [eval_mul, eval_C, eval_prod]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    simp only [eval_add, eval_X, eval_C]
    ring
  · rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.2 ⟨Ne.symm h, hi₀⟩) (by simp), mul_zero]

/-- **Bridge from the numerator to the sum of fractions**, for any ring homomorphism `φ` from `K[X]`
to a field that sends no linear factor to zero: `φ(numerator) = (sum of fractions) * φ(denominator)`.
With `φ = evaluation at β` this is the statement away from the poles; with `φ : K[X] → K(X)` it is
the statement about rational functions. -/
theorem map_fracNum {L : Type*} [Field L] (φ : K[X] →+* L) {I : Finset α} (b : α → K)
    {S : Finset ι} {r : ι → α} (c : ι → K) (hr : ∀ k ∈ S, r k ∈ I)
    (hφ : ∀ i ∈ I, φ (X + C (b i)) ≠ 0) :
    φ (fracNum I b S r c)
      = (∑ k ∈ S, φ (C (c k)) / φ (X + C (b (r k)))) * φ (fracDen I b) := by
  rw [fracNum, fracDen, map_sum, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [map_mul, map_prod, map_prod, ← mul_prod_erase I _ (hr k hk)]
  have := hφ _ (hr k hk)
  field_simp

/-- **Two numerators of the same sum of fractions agree after cross-multiplication.**
If term `k` removes a factor with the same value in both index sets, then
`num * den' = num' * den`.  This relates the row-indexed numerator to the value-indexed one. -/
theorem fracNum_mul_fracDen {I : Finset α} (b : α → K) {I' : Finset α'} (b' : α' → K)
    {S : Finset ι} {r : ι → α} {r' : ι → α'} (c : ι → K)
    (hr : ∀ k ∈ S, r k ∈ I) (hr' : ∀ k ∈ S, r' k ∈ I') (hb : ∀ k ∈ S, b (r k) = b' (r' k)) :
    fracNum I b S r c * fracDen I' b' = fracNum I' b' S r' c * fracDen I b := by
  simp only [fracNum, fracDen, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_prod_erase I' _ (hr' k hk), ← mul_prod_erase I _ (hr k hk), hb k hk]
  ring

/-! ## 1. The multiplied-out polynomial and the core lemma (weighted form) -/

/-- **The LogUp identity as one polynomial, fully multiplied out, no division, no merging.**
`crossPoly S a c T b m` is `(∑ c k / (X + a k) - ∑ m k / (X + b k))` times the product of all the
`#S + #T` denominators.  Its value at `β` is given by `eval_crossPoly`. -/
noncomputable def crossPoly (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K) : K[X] :=
  fracNum S a S id c * fracDen T b - fracNum T b T id m * fracDen S a

/-- The value of `crossPoly` at a challenge `β`: left side minus right side of the multiplied-out
identity.  No inverse appears, so the formula is meaningful at every `β`, poles included. -/
theorem eval_crossPoly (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K) (β : K) :
    (crossPoly S a c T b m).eval β
      = (∑ k ∈ S, c k * ∏ k' ∈ S.erase k, (β + a k')) * ∏ i ∈ T, (β + b i)
        - (∑ i ∈ T, m i * ∏ i' ∈ T.erase i, (β + b i')) * ∏ k ∈ S, (β + a k) := by
  simp [crossPoly, fracNum, fracDen, eval_finsetSum, eval_prod]

/-- One half of the multiplied-out polynomial has degree at most `#S + #T - 1`.
(If `S` is empty the numerator is zero; otherwise it has degree at most `#S - 1`.) -/
theorem natDegree_fracNum_mul_fracDen_le (S : Finset ι) (a c : ι → K) (T : Finset κ) (b : κ → K) :
    (fracNum S a S id c * fracDen T b).natDegree ≤ #S + #T - 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [fracNum]
  · have h1 := natDegree_fracNum_le a c (I := S) (S := S) (r := id) (fun k hk => hk)
    have h2 := natDegree_fracDen_le T b
    have h3 := natDegree_mul_le (p := fracNum S a S id c) (q := fracDen T b)
    have := hS.card_pos
    omega

/-- The multiplied-out polynomial has degree at most `#S + #T - 1`.
(One of the two products may be absent; the bound still holds, with truncated subtraction.) -/
theorem natDegree_crossPoly_le (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K) :
    (crossPoly S a c T b m).natDegree ≤ #S + #T - 1 := by
  rw [crossPoly]
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_fracNum_mul_fracDen_le S a c T b) ?_)
  have := natDegree_fracNum_mul_fracDen_le T b m S a
  omega

/-- The multiplied-out polynomial, times the denominator over the distinct values `V`, is the
difference of the two value-indexed numerators times all the row denominators.
This is how the "repetitions kept" form is reduced to the "equal values merged" form. -/
theorem crossPoly_mul_fracDen (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K)
    {V : Finset K} (ha : ∀ k ∈ S, a k ∈ V) (hb : ∀ k ∈ T, b k ∈ V) :
    crossPoly S a c T b m * fracDen V id
      = (fracNum V id S a c - fracNum V id T b m) * (fracDen S a * fracDen T b) := by
  have h1 := fracNum_mul_fracDen (I := S) a (I' := V) id (r := id) (r' := a) c
    (fun k hk => hk) ha (fun _ _ => rfl)
  have h2 := fracNum_mul_fracDen (I := T) b (I' := V) id (r := id) (r' := b) m
    (fun k hk => hk) hb (fun _ _ => rfl)
  rw [crossPoly]
  linear_combination fracDen T b * h1 - fracDen S a * h2

/-- **Value of the merged numerator difference at a pole `-v`**: the difference of the two net
weights of the value `v`, times a non-zero product of differences of distinct values. -/
theorem eval_neg_fracNum_sub (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K)
    {V : Finset K} {v : K} (hv : v ∈ V) :
    (fracNum V id S a c - fracNum V id T b m).eval (-v)
      = (∑ k ∈ S with a k = v, c k - ∑ k ∈ T with b k = v, m k) * ∏ w ∈ V.erase v, (w - v) := by
  have e1 := eval_neg_fracNum (I := V) id S a c hv
  have e2 := eval_neg_fracNum (I := V) id T b m hv
  simp only [id_eq] at e1 e2
  rw [eval_sub, e1, e2, sub_mul]

/-- **Core lemma, weighted form (uniqueness of partial fractions with simple poles).**
If the multiplied-out polynomial is the zero polynomial, then at EVERY value `v` the total weight
carried by the left rows with value `v` equals the total weight of the right rows with value `v`.
No hypothesis on the characteristic, none on the weights. -/
theorem netWeight_eq_of_crossPoly_eq_zero {S : Finset ι} {a c : ι → K} {T : Finset κ} {b m : κ → K}
    (h : crossPoly S a c T b m = 0) (v : K) :
    ∑ k ∈ S with a k = v, c k = ∑ k ∈ T with b k = v, m k := by
  set V : Finset K := S.image a ∪ T.image b with hV
  have ha : ∀ k ∈ S, a k ∈ V := fun k hk => mem_union_left _ (mem_image_of_mem a hk)
  have hb : ∀ k ∈ T, b k ∈ V := fun k hk => mem_union_right _ (mem_image_of_mem b hk)
  by_cases hv : v ∈ V
  · have key := crossPoly_mul_fracDen S a c T b m ha hb
    rw [h, zero_mul] at key
    have hN : fracNum V id S a c - fracNum V id T b m = 0 :=
      (mul_eq_zero.1 key.symm).resolve_right
        (mul_ne_zero (fracDen_ne_zero _ _) (fracDen_ne_zero _ _))
    have hev := eval_neg_fracNum_sub S a c T b m hv
    rw [hN, eval_zero] at hev
    have hprod : ∏ w ∈ V.erase v, (w - v) ≠ 0 :=
      prod_ne_zero_iff.2 fun w hw => sub_ne_zero.2 (ne_of_mem_erase hw)
    exact sub_eq_zero.1 ((mul_eq_zero.1 hev.symm).resolve_right hprod)
  · have e1 : S.filter (fun k => a k = v) = ∅ :=
      filter_eq_empty_iff.2 fun k hk hkv => hv (hkv ▸ ha k hk)
    have e2 : T.filter (fun k => b k = v) = ∅ :=
      filter_eq_empty_iff.2 fun k hk hkv => hv (hkv ▸ hb k hk)
    rw [e1, e2, sum_empty, sum_empty]

/-- **Uniqueness of partial fractions with simple poles, both directions.**  The multiplied-out
polynomial is the zero polynomial exactly when the two net weights agree at every value.
(The direction used by soundness is `netWeight_eq_of_crossPoly_eq_zero`; the other one counts roots.) -/
theorem crossPoly_eq_zero_iff_netWeight (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K) :
    crossPoly S a c T b m = 0 ↔
      ∀ v, ∑ k ∈ S with a k = v, c k = ∑ k ∈ T with b k = v, m k := by
  refine ⟨fun h v => netWeight_eq_of_crossPoly_eq_zero h v, fun h => ?_⟩
  set V : Finset K := S.image a ∪ T.image b with hV
  have ha : ∀ k ∈ S, a k ∈ V := fun k hk => mem_union_left _ (mem_image_of_mem a hk)
  have hb : ∀ k ∈ T, b k ∈ V := fun k hk => mem_union_right _ (mem_image_of_mem b hk)
  by_cases hVne : V.Nonempty
  · set N : K[X] := fracNum V id S a c - fracNum V id T b m with hN
    have hN0 : N = 0 := by
      by_contra hne
      have hroots : (V.image fun w => -w).val ⊆ N.roots := by
        intro β hβ
        rw [Finset.mem_val] at hβ
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hβ
        rw [mem_roots hne, IsRoot.def, hN, eval_neg_fracNum_sub S a c T b m hw, h w, sub_self,
          zero_mul]
      have h1 := card_le_degree_of_subset_roots hroots
      rw [card_image_of_injective _ neg_injective] at h1
      have h2 : N.natDegree ≤ #V - 1 := (natDegree_sub_le _ _).trans
        (max_le (natDegree_fracNum_le id c ha) (natDegree_fracNum_le id m hb))
      have h3 := hVne.card_pos
      omega
    have key := crossPoly_mul_fracDen S a c T b m ha hb
    rw [← hN, hN0, zero_mul] at key
    exact (mul_eq_zero.1 key).resolve_right (fracDen_ne_zero _ _)
  · have hS : S = ∅ := by
      by_contra hS
      obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.2 hS
      exact hVne ⟨a k, ha k hk⟩
    have hT : T = ∅ := by
      by_contra hT
      obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.2 hT
      exact hVne ⟨b k, hb k hk⟩
    rw [hS, hT]
    simp [crossPoly, fracNum]

/-- Non-vacuity of the weighted core and of its converse: over `ZMod 5`, rows `1, 3` with weights
`1, 0` against the table `1` with multiplicity `1`; the polynomial is zero, and the net weights
agree at every value (at `3` both are `0`, although `3` is not a table value). -/
example : crossPoly univ (![1, 3] : Fin 2 → ZMod 5) ![1, 0] univ (![1] : Fin 1 → ZMod 5) ![1] = 0
    ∧ ∀ v : ZMod 5, ∑ k with (![1, 3] : Fin 2 → ZMod 5) k = v, (![1, 0] : Fin 2 → ZMod 5) k
        = ∑ k with (![1] : Fin 1 → ZMod 5) k = v, (![1] : Fin 1 → ZMod 5) k :=
  ⟨(crossPoly_eq_zero_iff_netWeight _ _ _ _ _ _).2 (by decide), by decide⟩

/-- Contrapositive of the core: if the two net weights differ at one value, the multiplied-out
polynomial is not the zero polynomial. -/
theorem crossPoly_ne_zero_of_netWeight_ne {S : Finset ι} {a c : ι → K} {T : Finset κ} {b m : κ → K}
    {v : K} (hv : ∑ k ∈ S with a k = v, c k ≠ ∑ k ∈ T with b k = v, m k) :
    crossPoly S a c T b m ≠ 0 :=
  fun h => hv (netWeight_eq_of_crossPoly_eq_zero h v)

/-- A non-zero multiplied-out polynomial vanishes at no more than `#S + #T - 1` points of any finite
challenge set `Ch` (which may be a strict subset of the field).  Poles need no separate treatment:
the polynomial is defined there and a pole is counted exactly when the polynomial vanishes at it. -/
theorem card_filter_eval_crossPoly_le {S : Finset ι} {a c : ι → K} {T : Finset κ} {b m : κ → K}
    (h0 : crossPoly S a c T b m ≠ 0) (Ch : Finset K) :
    #{β ∈ Ch | (crossPoly S a c T b m).eval β = 0} ≤ #S + #T - 1 := by
  refine (card_le_degree_of_subset_roots (p := crossPoly S a c T b m) ?_).trans
    (natDegree_crossPoly_le S a c T b m)
  intro β hβ
  rw [Finset.mem_val, mem_filter] at hβ
  exact (mem_roots h0).2 hβ.2

/-! ## 1b. Bridges: away from the poles, and in `K(X)` -/

/-- For any ring homomorphism `φ` from `K[X]` to a field that kills no denominator, the image of the
multiplied-out polynomial is zero exactly when the two sums of fractions are equal. -/
theorem map_crossPoly_eq_zero_iff {L : Type*} [Field L] (φ : K[X] →+* L) (S : Finset ι)
    (a c : ι → K) (T : Finset κ) (b m : κ → K)
    (ha : ∀ k ∈ S, φ (X + C (a k)) ≠ 0) (hb : ∀ k ∈ T, φ (X + C (b k)) ≠ 0) :
    φ (crossPoly S a c T b m) = 0 ↔
      ∑ k ∈ S, φ (C (c k)) / φ (X + C (a k)) = ∑ k ∈ T, φ (C (m k)) / φ (X + C (b k)) := by
  have h1 : φ (fracDen S a) ≠ 0 := by rw [fracDen, map_prod]; exact prod_ne_zero_iff.2 ha
  have h2 : φ (fracDen T b) ≠ 0 := by rw [fracDen, map_prod]; exact prod_ne_zero_iff.2 hb
  have e : φ (crossPoly S a c T b m)
      = (∑ k ∈ S, φ (C (c k)) / φ (X + C (a k)) - ∑ k ∈ T, φ (C (m k)) / φ (X + C (b k)))
          * (φ (fracDen S a) * φ (fracDen T b)) := by
    rw [crossPoly, map_sub, map_mul, map_mul,
      map_fracNum φ a c (r := id) (fun k hk => hk) ha,
      map_fracNum φ b m (r := id) (fun k hk => hk) hb]
    simp only [id_eq]
    ring
  rw [e, mul_eq_zero, sub_eq_zero]
  exact or_iff_left (mul_ne_zero h1 h2)

/-- **Away from the poles** the multiplied-out identity at `β` is the identity between the two sums
of fractions evaluated at `β`.  (At a pole Lean's `x / 0 = 0` would make the right side junk; this
is why every counting statement below is about the multiplied-out form.) -/
theorem eval_crossPoly_eq_zero_iff (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K)
    {β : K} (ha : ∀ k ∈ S, β + a k ≠ 0) (hb : ∀ k ∈ T, β + b k ≠ 0) :
    (crossPoly S a c T b m).eval β = 0 ↔
      ∑ k ∈ S, c k / (β + a k) = ∑ k ∈ T, m k / (β + b k) := by
  have := map_crossPoly_eq_zero_iff (evalRingHom β) S a c T b m
    (by simpa using ha) (by simpa using hb)
  simpa using this

/-- **In the field of rational functions** the multiplied-out polynomial is zero exactly when
`∑ c k / (X + a k) = ∑ m k / (X + b k)` holds in `K(X)`.  This is the dictionary between the
polynomial statements of this file and the statement of the paper. -/
theorem crossPoly_eq_zero_iff_ratFunc (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K) :
    crossPoly S a c T b m = 0 ↔
      (∑ k ∈ S, RatFunc.C (c k) / (RatFunc.X + RatFunc.C (a k)) : RatFunc K)
        = ∑ k ∈ T, RatFunc.C (m k) / (RatFunc.X + RatFunc.C (b k)) := by
  have hne : ∀ v : K, algebraMap K[X] (RatFunc K) (X + C v) ≠ 0 := fun v =>
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 (monic_X_add_C v).ne_zero
  have := map_crossPoly_eq_zero_iff (algebraMap K[X] (RatFunc K)) S a c T b m
    (fun k _ => hne _) (fun k _ => hne _)
  rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective K)] at this
  simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_X] using this

/-! ## 2. Characteristic, boolean selectors, and set inclusion (Haböck's Lemma 5, "only if") -/

/-- The characteristic hypothesis in the form the proofs use: no positive count up to `N` is zero
in `K`.  It follows from "the characteristic is `0` or greater than `N`". -/
theorem natCast_ne_zero_of_charP (p : ℕ) [CharP K p] {N : ℕ} (hp : p = 0 ∨ N < p) :
    ∀ n : ℕ, 0 < n → n ≤ N → (n : K) ≠ 0 := by
  intro n h0 hn hz
  have hdvd := (CharP.cast_eq_zero_iff K p n).1 hz
  rcases hp with hp | hp
  · rw [hp, zero_dvd_iff] at hdvd
    omega
  · have := Nat.le_of_dvd h0 hdvd
    omega

/-- **The net weights differ at a selected value outside the table.**  With a boolean selector the
left net weight at `f j₀` is the NUMBER of selected rows carrying that value, cast into `K`; it is
positive and at most the number of selected rows, hence non-zero in `K`; the right one is an empty sum. -/
theorem netWeight_ne_of_not_mem [Fintype ι] [Fintype κ] {s f : ι → K} {t : κ → K} (m : κ → K)
    (hs : ∀ j, s j = 0 ∨ s j = 1)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ #{j | s j = 1} → (n : K) ≠ 0)
    {j₀ : ι} (hj₀ : s j₀ = 1) (hnot : ∀ i, t i ≠ f j₀) :
    ∑ j with f j = f j₀, s j ≠ ∑ i with t i = f j₀, m i := by
  have e2 : (univ.filter fun i => t i = f j₀) = ∅ := filter_eq_empty_iff.2 fun i _ => hnot i
  have e1 : ∑ k ∈ univ with f k = f j₀, s k
      = ((#((univ.filter fun k => f k = f j₀).filter fun k => s k = 1) : ℕ) : K) := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun k _ => ?_
    rcases hs k with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [e1, e2, sum_empty]
  exact hchar _ (card_pos.2 ⟨j₀, by simp [hj₀]⟩)
    (card_le_card (filter_subset_filter _ (filter_subset _ _)))

/-- **Selector version of the core lemma.**  Rows with selector `0` contribute nothing, rows with
selector `1` contribute `1 / (X + f j)`.  If the multiplied-out polynomial vanishes, the selector is
boolean and no positive count up to the number of selected rows is zero in `K`, then every SELECTED
looked-up value is a table value.  `m` is arbitrary. -/
theorem mem_table_of_crossPoly_eq_zero [Fintype ι] [Fintype κ] {s f : ι → K} {t m : κ → K}
    (hs : ∀ j, s j = 0 ∨ s j = 1)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ #{j | s j = 1} → (n : K) ≠ 0)
    (h : crossPoly univ f s univ t m = 0) :
    ∀ j, s j = 1 → ∃ i, t i = f j := by
  intro j hj
  by_contra hne
  simp only [not_exists] at hne
  exact netWeight_ne_of_not_mem m hs hchar hj hne (netWeight_eq_of_crossPoly_eq_zero h (f j))

/-- Selector version, non-vacuity: over `ZMod 5`, rows `1, 3` with selectors `1, 0`, table `1` with
multiplicity `1`.  All hypotheses hold; the unselected value `3` is not in the table, the selected
value `1` is. -/
example : crossPoly univ (![1, 3] : Fin 2 → ZMod 5) ![1, 0] univ (![1] : Fin 1 → ZMod 5) ![1] = 0
    ∧ (∀ j, (![1, 0] : Fin 2 → ZMod 5) j = 0 ∨ (![1, 0] : Fin 2 → ZMod 5) j = 1)
    ∧ ¬ ∃ i, (![1] : Fin 1 → ZMod 5) i = (![1, 3] : Fin 2 → ZMod 5) 1 :=
  ⟨(crossPoly_eq_zero_iff_netWeight _ _ _ _ _ _).2 (by decide), by decide, by decide⟩

/-- **Booleanity of the selector cannot be dropped.**  Over `ZMod 5`, the value `3` on two rows
with selectors `1` and `-1`, table `0` with multiplicity `0`: the polynomial identity holds, row `0`
has selector `1`, and `3` is not a table value.  Only "the selectors on value `3` sum to `0`" holds. -/
example : crossPoly univ (![3, 3] : Fin 2 → ZMod 5) ![1, -1] univ (![0] : Fin 1 → ZMod 5) ![0] = 0
    ∧ (![1, -1] : Fin 2 → ZMod 5) 0 = 1
    ∧ ¬ ∃ i, (![0] : Fin 1 → ZMod 5) i = (![3, 3] : Fin 2 → ZMod 5) 0 :=
  ⟨(crossPoly_eq_zero_iff_netWeight _ _ _ _ _ _).2 (by decide), by decide, by decide⟩

/-- **Core lemma, cleared-denominator form** (all rows active).  If the multiplied-out polynomial of
`∑_j 1/(X + f j) = ∑_i m i/(X + t i)` is the zero polynomial and no positive count up to the number
of rows is zero in `K`, then every `f j` is one of the `t i`. -/
theorem subset_table_of_crossPoly_eq_zero [Fintype ι] [Fintype κ] {f : ι → K} {t m : κ → K}
    (hchar : ∀ n : ℕ, 0 < n → n ≤ Fintype.card ι → (n : K) ≠ 0)
    (h : crossPoly univ f 1 univ t m = 0) : ∀ j, ∃ i, t i = f j :=
  fun j => mem_table_of_crossPoly_eq_zero (s := 1) (fun _ => Or.inr rfl)
    (fun n h0 hn => hchar n h0 (hn.trans (card_le_univ _))) h j rfl

/-- Non-vacuity of the core lemma: over `ZMod 5` the lookups `1, 2, 1` in the table `1, 2` with
multiplicities `2, 1` satisfy both hypotheses (zero polynomial, characteristic `5 > 3`). -/
example : ∀ j, ∃ i, (![1, 2] : Fin 2 → ZMod 5) i = (![1, 2, 1] : Fin 3 → ZMod 5) j :=
  subset_table_of_crossPoly_eq_zero (m := ![2, 1])
    (natCast_ne_zero_of_charP 5 (Or.inr (by simp)))
    ((crossPoly_eq_zero_iff_netWeight _ _ _ _ _ _).2 (by decide))

/-- **The characteristic condition cannot be dropped.**  Over `ZMod 2`, two copies of the value `0`
and the table `1` with multiplicity `0`: the polynomial identity holds (`1/X + 1/X = 0`), yet `0` is
not a table value. -/
example : crossPoly univ (![0, 0] : Fin 2 → ZMod 2) 1 univ (![1] : Fin 1 → ZMod 2) ![0] = 0
    ∧ ¬ ∃ i, (![1] : Fin 1 → ZMod 2) i = (![0, 0] : Fin 2 → ZMod 2) 0 :=
  ⟨(crossPoly_eq_zero_iff_netWeight _ _ _ _ _ _).2 (by decide), by decide⟩

/-- **Core lemma, rational-function form** (Haböck, ePrint 2022/1530, set-inclusion lemma, the
direction "equal sums imply inclusion"), exactly as on paper: `f : Fin N → K`, `t m : Fin M → K`,
characteristic `0` or greater than `N`, and `∑_j 1/(X + f j) = ∑_i m i/(X + t i)` in `K(X)`.
Then every `f j` is one of the `t i`. -/
theorem subset_table_of_ratFunc_eq {N M : ℕ} (p : ℕ) [CharP K p] (hp : p = 0 ∨ N < p)
    {f : Fin N → K} {t m : Fin M → K}
    (h : (∑ j, (RatFunc.X + RatFunc.C (f j))⁻¹ : RatFunc K)
        = ∑ i, RatFunc.C (m i) / (RatFunc.X + RatFunc.C (t i))) :
    ∀ j, ∃ i, t i = f j := by
  refine subset_table_of_crossPoly_eq_zero (m := m)
    (by simpa using natCast_ne_zero_of_charP (K := K) p hp) ?_
  rw [crossPoly_eq_zero_iff_ratFunc]
  simpa using h

/-- Non-vacuity of the rational-function form: in `(ZMod 5)(X)`,
`1/(X+1) + 1/(X+2) + 1/(X+1) = 2/(X+1) + 1/(X+2)`, and the characteristic `5` exceeds `N = 3`. -/
example : (∑ j, (RatFunc.X + RatFunc.C ((![1, 2, 1] : Fin 3 → ZMod 5) j))⁻¹ : RatFunc (ZMod 5))
    = ∑ i, RatFunc.C ((![2, 1] : Fin 2 → ZMod 5) i)
        / (RatFunc.X + RatFunc.C ((![1, 2] : Fin 2 → ZMod 5) i)) := by
  have h := (crossPoly_eq_zero_iff_ratFunc univ (![1, 2, 1] : Fin 3 → ZMod 5) 1 univ
    (![1, 2] : Fin 2 → ZMod 5) ![2, 1]).1
    ((crossPoly_eq_zero_iff_netWeight _ _ _ _ _ _).2 (by decide))
  simpa using h

/-- **The characteristic condition cannot be dropped, rational-function form.**  In `(ZMod 2)(X)`:
`1/(X+0) + 1/(X+0) = 0/(X+1)`, with `N = 2` not below the characteristic, and `0` not in the table. -/
example : (∑ j, (RatFunc.X + RatFunc.C ((![0, 0] : Fin 2 → ZMod 2) j))⁻¹ : RatFunc (ZMod 2))
    = ∑ i, RatFunc.C ((![0] : Fin 1 → ZMod 2) i)
        / (RatFunc.X + RatFunc.C ((![1] : Fin 1 → ZMod 2) i)) := by
  have h := (crossPoly_eq_zero_iff_ratFunc univ (![0, 0] : Fin 2 → ZMod 2) 1 univ
    (![1] : Fin 1 → ZMod 2) ![0]).1
    ((crossPoly_eq_zero_iff_netWeight _ _ _ _ _ _).2 (by decide))
  simpa using h

/-! ## 3. Counting forms over a finite challenge set -/

section Counting
variable [Fintype ι] [Fintype κ]

/-- **The LogUp identity at the challenge `β`, multiplied out, with selector `s`.**
`(∑_j s j ∏_{j'≠j} (β + f j')) ∏_i (β + t i) = (∑_i m i ∏_{i'≠i} (β + t i')) ∏_j (β + f j)`.
No division: the proposition is meaningful at every `β`. -/
def ClearedIdentity (s f : ι → K) (t m : κ → K) (β : K) : Prop :=
  (∑ j, s j * ∏ j' ∈ univ.erase j, (β + f j')) * ∏ i, (β + t i)
    = (∑ i, m i * ∏ i' ∈ univ.erase i, (β + t i')) * ∏ j, (β + f j)

instance (s f : ι → K) (t m : κ → K) : DecidablePred (ClearedIdentity s f t m) :=
  fun β => by unfold ClearedIdentity; infer_instance

/-- The multiplied-out identity at `β` says that `β` is a root of the multiplied-out polynomial.
(Unfolding of the definitions; holds at every `β`.) -/
theorem clearedIdentity_iff_eval (s f : ι → K) (t m : κ → K) (β : K) :
    ClearedIdentity s f t m β ↔ (crossPoly univ f s univ t m).eval β = 0 := by
  rw [eval_crossPoly, sub_eq_zero, ClearedIdentity]

/-- **Counting form, weighted.**  If at some value the selector weights of the looked-up rows and
the multiplicities of the table rows have different totals, then the multiplied-out identity holds
for at most `N + M - 1` challenges of any finite set `Ch` (`N` looked-up rows, `M` table rows). -/
theorem card_clearedIdentity_le_of_netWeight_ne {s f : ι → K} {t m : κ → K} {v : K}
    (hv : ∑ j with f j = v, s j ≠ ∑ i with t i = v, m i) (Ch : Finset K) :
    #{β ∈ Ch | ClearedIdentity s f t m β} ≤ Fintype.card ι + Fintype.card κ - 1 := by
  have := card_filter_eval_crossPoly_le (crossPoly_ne_zero_of_netWeight_ne hv) Ch
  rw [card_univ, card_univ] at this
  refine le_trans (le_of_eq ?_) this
  congr 1
  exact filter_congr fun β _ => clearedIdentity_iff_eval s f t m β

/-- **Counting form, boolean selector (the form the plan needs).**  If some selected looked-up value
`f j₀` is not in the table, then whatever the multiplicities `m`, the multiplied-out identity holds
for at most `N + M - 1` challenges `β` in `Ch`.  A `β` equal to a pole is counted like any other:
it is in the count exactly when the multiplied-out identity holds there. -/
theorem card_clearedIdentity_le {s f : ι → K} {t : κ → K} (m : κ → K)
    (hs : ∀ j, s j = 0 ∨ s j = 1)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ #{j | s j = 1} → (n : K) ≠ 0)
    {j₀ : ι} (hj₀ : s j₀ = 1) (hnot : ∀ i, t i ≠ f j₀) (Ch : Finset K) :
    #{β ∈ Ch | ClearedIdentity s f t m β} ≤ Fintype.card ι + Fintype.card κ - 1 := by
  have h0 : crossPoly univ f s univ t m ≠ 0 := fun h => by
    obtain ⟨i, hi⟩ := mem_table_of_crossPoly_eq_zero hs hchar h j₀ hj₀
    exact hnot i hi
  have := card_filter_eval_crossPoly_le h0 Ch
  rw [card_univ, card_univ] at this
  refine le_trans (le_of_eq ?_) this
  congr 1
  exact filter_congr fun β _ => clearedIdentity_iff_eval s f t m β

/-- Counting form, the bound is attained: over `ZMod 5`, lookups `3, 4` (both outside the table),
table `1` with multiplicity `1`; the multiplied-out identity holds at exactly `2 = N + M - 1`
challenges. -/
example : #{β ∈ (univ : Finset (ZMod 5)) |
    ClearedIdentity 1 (![3, 4] : Fin 2 → ZMod 5) (![1] : Fin 1 → ZMod 5) ![1] β} = 2 := by
  decide

/-- Counting form, the theorem applied to the same data (its hypotheses are satisfiable). -/
example : #{β ∈ (univ : Finset (ZMod 5)) |
    ClearedIdentity 1 (![3, 4] : Fin 2 → ZMod 5) (![1] : Fin 1 → ZMod 5) ![1] β} ≤ 2 :=
  card_clearedIdentity_le (s := 1) (j₀ := 0) ![1] (fun _ => Or.inr rfl)
    (fun n h0 hn => natCast_ne_zero_of_charP 5 (N := 2) (Or.inr (by norm_num)) n h0
      (hn.trans (by decide)))
    rfl (by decide) univ

/-- **The characteristic condition cannot be dropped in the counting form either.**  Over `ZMod 2`,
two copies of `0` and an empty table: the multiplied-out identity holds at both challenges, more
than `N + M - 1 = 1`. -/
example : #{β ∈ (univ : Finset (ZMod 2)) |
    ClearedIdentity 1 (![0, 0] : Fin 2 → ZMod 2) (![] : Fin 0 → ZMod 2) ![] β} = 2 := by
  decide

end Counting

/-- **Counting form with every pole declared bad (the shape a row-level proof consumes).**
If the net weights differ at one value `v`, there is a set `Bad` of at most `2 * #V - 1` challenges
(`V` = the distinct values on both sides: `#V` poles and at most `#V - 1` roots) outside of which no
denominator vanishes and the two sums of fractions are different. -/
theorem exists_bad_finset (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K) (v : K)
    (hv : ∑ k ∈ S with a k = v, c k ≠ ∑ k ∈ T with b k = v, m k) :
    ∃ Bad : Finset K, #Bad ≤ 2 * #(S.image a ∪ T.image b) - 1 ∧
      ∀ β ∉ Bad, (∀ k ∈ S, β + a k ≠ 0) ∧ (∀ k ∈ T, β + b k ≠ 0) ∧
        ∑ k ∈ S, c k / (β + a k) ≠ ∑ k ∈ T, m k / (β + b k) := by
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
  set N : K[X] := fracNum V id S a c - fracNum V id T b m with hN
  have hNv : N.eval (-v) ≠ 0 := by
    rw [hN, eval_neg_fracNum_sub S a c T b m hvV]
    exact mul_ne_zero (sub_ne_zero.2 hv)
      (prod_ne_zero_iff.2 fun w hw => sub_ne_zero.2 (ne_of_mem_erase hw))
  have hN0 : N ≠ 0 := fun h => hNv (by rw [h, eval_zero])
  have hdeg : N.natDegree ≤ #V - 1 :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_fracNum_le id c ha) (natDegree_fracNum_le id m hb))
  have hVpos : 0 < #V := card_pos.2 ⟨v, hvV⟩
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
    have e1 := map_fracNum (evalRingHom β) id c ha hφ
    have e2 := map_fracNum (evalRingHom β) id m hb hφ
    have : N.eval β = 0 := by
      have e3 : N.eval β = evalRingHom β (fracNum V id S a c) - evalRingHom β (fracNum V id T b m) := by
        simp [hN]
      rw [e3, e1, e2, ← sub_mul]
      simp only [coe_evalRingHom, eval_C, eval_add, eval_X, id_eq]
      rw [heq, sub_self, zero_mul]
    exact hβ (mem_union_right _ (Multiset.mem_toFinset.2 ((mem_roots hN0).2 this)))

/-- The same bound as a count over a finite challenge set `Ch`: the challenges of `Ch` that are a
pole of either side, or at which the two sums of fractions (with Lean's `x / 0 = 0`) agree, number
at most `2 * #V - 1`. -/
theorem card_pole_or_eq_le (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K) (v : K)
    (hv : ∑ k ∈ S with a k = v, c k ≠ ∑ k ∈ T with b k = v, m k) (Ch : Finset K) :
    #{β ∈ Ch | (∃ k ∈ S, β + a k = 0) ∨ (∃ k ∈ T, β + b k = 0) ∨
        ∑ k ∈ S, c k / (β + a k) = ∑ k ∈ T, m k / (β + b k)}
      ≤ 2 * #(S.image a ∪ T.image b) - 1 := by
  obtain ⟨Bad, hcard, hBad⟩ := exists_bad_finset S a c T b m v hv
  refine (card_le_card fun β hβ => ?_).trans hcard
  by_contra hnot
  obtain ⟨h1, h2, h3⟩ := hBad β hnot
  rcases (mem_filter.1 hβ).2 with ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | h
  · exact h1 k hk h
  · exact h2 k hk h
  · exact h3 h

/-- **Set inclusion with its error, poles declared bad** (the evaluation form of Haböck's Lemma 5).
If some selected looked-up value `f j₀` is not in the table, then for every `m` all `β` outside a
set of at most `2 * (N + M) - 1` values avoid every pole and make the two sums of fractions differ. -/
theorem exists_bad_finset_of_not_mem [Fintype ι] [Fintype κ] {s f : ι → K} {t : κ → K} (m : κ → K)
    (hs : ∀ j, s j = 0 ∨ s j = 1)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ #{j | s j = 1} → (n : K) ≠ 0)
    {j₀ : ι} (hj₀ : s j₀ = 1) (hnot : ∀ i, t i ≠ f j₀) :
    ∃ Bad : Finset K, #Bad ≤ 2 * (Fintype.card ι + Fintype.card κ) - 1 ∧
      ∀ β ∉ Bad, (∀ j, β + f j ≠ 0) ∧ (∀ i, β + t i ≠ 0) ∧
        ∑ j, s j / (β + f j) ≠ ∑ i, m i / (β + t i) := by
  obtain ⟨Bad, hcard, hBad⟩ := exists_bad_finset univ f s univ t m (f j₀)
    (netWeight_ne_of_not_mem m hs hchar hj₀ hnot)
  refine ⟨Bad, ?_, fun β hβ => ?_⟩
  · have h1 : #(univ.image f ∪ univ.image t) ≤ Fintype.card ι + Fintype.card κ :=
      (card_union_le _ _).trans
        (add_le_add (card_image_le.trans (le_of_eq card_univ))
          (card_image_le.trans (le_of_eq card_univ)))
    omega
  · obtain ⟨h1, h2, h3⟩ := hBad β hβ
    exact ⟨fun j => h1 j (mem_univ j), fun i => h2 i (mem_univ i), h3⟩

/-- Bad-set form applied: over `ZMod 5`, lookups `3, 4`, table `1`; at most
`2 * (2 + 1) - 1 = 5` bad challenges.  (Over so small a field the bound is the whole field: the
statement has content only when the challenge set has more than `2 * (N + M) - 1` elements.) -/
example : ∃ Bad : Finset (ZMod 5), #Bad ≤ 5 ∧ ∀ β ∉ Bad,
    (∀ j, β + (![3, 4] : Fin 2 → ZMod 5) j ≠ 0) ∧ (∀ i, β + (![1] : Fin 1 → ZMod 5) i ≠ 0) ∧
      ∑ j, (1 : Fin 2 → ZMod 5) j / (β + (![3, 4] : Fin 2 → ZMod 5) j)
        ≠ ∑ i, (![1] : Fin 1 → ZMod 5) i / (β + (![1] : Fin 1 → ZMod 5) i) :=
  exists_bad_finset_of_not_mem (K := ZMod 5) (s := 1) (f := ![3, 4]) (t := ![1]) (j₀ := 0) ![1]
    (fun _ => Or.inr rfl)
    (fun n h0 hn => natCast_ne_zero_of_charP 5 (N := 2) (Or.inr (by norm_num)) n h0
      (hn.trans (by decide)))
    rfl (by decide)

/-- The pole-inclusive count is not vacuous and is sharp here: over `ZMod 5`, one lookup `3`, table
`1` with multiplicity `2`; exactly `3 = 2 * #V - 1` challenges are a pole or satisfy the identity. -/
example : #{β ∈ (univ : Finset (ZMod 5)) |
    (∃ k ∈ (univ : Finset (Fin 1)), β + (![3] : Fin 1 → ZMod 5) k = 0) ∨
    (∃ k ∈ (univ : Finset (Fin 1)), β + (![1] : Fin 1 → ZMod 5) k = 0) ∨
      ∑ k ∈ (univ : Finset (Fin 1)), (1 : Fin 1 → ZMod 5) k / (β + (![3] : Fin 1 → ZMod 5) k)
        = ∑ k ∈ (univ : Finset (Fin 1)), (![2] : Fin 1 → ZMod 5) k / (β + (![1] : Fin 1 → ZMod 5) k)}
    = 3 := by
  decide

/-! ## 4. What happens at the poles -/

/-- **At a pole of the left side**, `β = -(a k₀)`: the multiplied-out polynomial takes the value
`c k₀ * ∏_{k ≠ k₀} (a k - a k₀) * ∏_i (b i - a k₀)`.  So the multiplied-out identity HOLDS there
exactly when the row has weight zero, or its value occurs on another left row, or it is a right
value; at a simple pole outside the table with non-zero weight it FAILS. -/
theorem eval_crossPoly_neg_left (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K)
    {k₀ : ι} (hk₀ : k₀ ∈ S) :
    (crossPoly S a c T b m).eval (-(a k₀))
      = c k₀ * (∏ k ∈ S.erase k₀, (a k - a k₀)) * ∏ i ∈ T, (b i - a k₀) := by
  have e := eval_neg_fracNum (I := S) a S id c hk₀
  have hz : (fracDen S a).eval (-(a k₀)) = 0 := by
    rw [fracDen, eval_prod]
    exact prod_eq_zero hk₀ (by simp)
  have hd : (fracDen T b).eval (-(a k₀)) = ∏ i ∈ T, (b i - a k₀) := by
    rw [fracDen, eval_prod]
    refine prod_congr rfl fun i _ => ?_
    simp only [eval_add, eval_X, eval_C]
    ring
  have hsum : ∑ k ∈ S with id k = k₀, c k = c k₀ := by
    rw [sum_filter]
    simp [hk₀]
  rw [crossPoly, eval_sub, eval_mul, eval_mul, e, hz, hd, hsum, mul_zero, sub_zero]

/-- **At a pole of the right side**, `β = -(b i₀)`: the multiplied-out polynomial takes the value
`-(m i₀ * ∏_{i ≠ i₀} (b i - b i₀) * ∏_k (a k - b i₀))`.  So the multiplied-out identity holds there
exactly when the multiplicity `m i₀` is zero, or the table value is repeated, or it is looked up. -/
theorem eval_crossPoly_neg_right (S : Finset ι) (a c : ι → K) (T : Finset κ) (b m : κ → K)
    {i₀ : κ} (hi₀ : i₀ ∈ T) :
    (crossPoly S a c T b m).eval (-(b i₀))
      = -(m i₀ * (∏ i ∈ T.erase i₀, (b i - b i₀)) * ∏ k ∈ S, (a k - b i₀)) := by
  have e := eval_neg_fracNum (I := T) b T id m hi₀
  have hz : (fracDen T b).eval (-(b i₀)) = 0 := by
    rw [fracDen, eval_prod]
    exact prod_eq_zero hi₀ (by simp)
  have hd : (fracDen S a).eval (-(b i₀)) = ∏ k ∈ S, (a k - b i₀) := by
    rw [fracDen, eval_prod]
    refine prod_congr rfl fun i _ => ?_
    simp only [eval_add, eval_X, eval_C]
    ring
  have hsum : ∑ k ∈ T with id k = i₀, m k = m i₀ := by
    rw [sum_filter]
    simp [hi₀]
  rw [crossPoly, eval_sub, eval_mul, eval_mul, e, hz, hd, hsum, mul_zero, zero_sub]

/-- At the poles, concretely, over `ZMod 5` with table `1`, multiplicity `1`, and `β = 2 = -3`:
with the lookups `3, 4` (a simple pole outside the table) the multiplied-out identity fails at `β`;
with the lookups `3, 3` (a repeated pole) it holds at `β`, although `3` is not in the table. -/
example : ¬ ClearedIdentity 1 (![3, 4] : Fin 2 → ZMod 5) (![1] : Fin 1 → ZMod 5) ![1] 2
    ∧ ClearedIdentity 1 (![3, 3] : Fin 2 → ZMod 5) (![1] : Fin 1 → ZMod 5) ![1] 2 := by
  decide

/-! ## 5. The converse: multiplicities exist (verifier-side completeness) -/

/-- **Multiplicities exist, generic form.**  If every row of `S` with non-zero weight has its value
in the table, there are field elements `m i` with `∑_{j ∈ S} c j • g (f j) = ∑_i m i • g (t i)`, for
ANY function `g` of the value (`g v = 1/(X + v)` or `g v = 1/(β + v)`).  No characteristic
hypothesis: each row sends its weight to one table row of its choice. -/
theorem exists_multiplicities_sum {L : Type*} [CommSemiring L] (w : K →+ L) (g : K → L)
    (S : Finset ι) (c f : ι → K) [Fintype κ] (t : κ → K)
    (hsub : ∀ j ∈ S, c j ≠ 0 → ∃ i, t i = f j) :
    ∃ m : κ → K, ∑ j ∈ S, w (c j) * g (f j) = ∑ i, w (m i) * g (t i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j₀ S hj₀ ih =>
    obtain ⟨m, hm⟩ := ih fun j hj => hsub j (mem_insert_of_mem hj)
    rw [sum_insert hj₀, hm]
    by_cases hc : c j₀ = 0
    · exact ⟨m, by simp [hc]⟩
    · obtain ⟨i₀, hi₀⟩ := hsub j₀ (mem_insert_self _ _) hc
      refine ⟨fun i => m i + if i = i₀ then c j₀ else 0, ?_⟩
      simp [add_mul, sum_add_distrib, apply_ite w, ite_mul, hi₀, add_comm]

/-- **Multiplicities exist, rational-function form.**  If every looked-up value with non-zero
selector is a table value, some `m` makes `∑_j s j/(X + f j) = ∑_i m i/(X + t i)` hold in `K(X)`. -/
theorem exists_multiplicities_ratFunc [Fintype ι] [Fintype κ] (s f : ι → K) (t : κ → K)
    (hsub : ∀ j, s j ≠ 0 → ∃ i, t i = f j) :
    ∃ m : κ → K, (∑ j, RatFunc.C (s j) / (RatFunc.X + RatFunc.C (f j)) : RatFunc K)
      = ∑ i, RatFunc.C (m i) / (RatFunc.X + RatFunc.C (t i)) := by
  obtain ⟨m, hm⟩ := exists_multiplicities_sum (L := RatFunc K)
    (RatFunc.C : K →+* RatFunc K).toAddMonoidHom
    (fun v => (RatFunc.X + RatFunc.C v)⁻¹) univ s f t (fun j _ => hsub j)
  exact ⟨m, by simpa [div_eq_mul_inv] using hm⟩

/-- **Multiplicities exist, multiplied-out form** (the converse the verifier-side completeness
needs).  Under the same hypothesis some `m`, chosen before `β`, makes the multiplied-out polynomial
zero, hence the multiplied-out identity true at EVERY challenge `β`, poles included. -/
theorem exists_multiplicities [Fintype ι] [Fintype κ] (s f : ι → K) (t : κ → K)
    (hsub : ∀ j, s j ≠ 0 → ∃ i, t i = f j) :
    ∃ m : κ → K, crossPoly univ f s univ t m = 0 ∧ ∀ β, ClearedIdentity s f t m β := by
  obtain ⟨m, hm⟩ := exists_multiplicities_ratFunc s f t hsub
  have h0 := (crossPoly_eq_zero_iff_ratFunc univ f s univ t m).2 hm
  exact ⟨m, h0, fun β => (clearedIdentity_iff_eval s f t m β).2 (by rw [h0, eval_zero])⟩

/-- Converse, non-vacuity: over `ZMod 5` the lookups `1, 2, 1` in the table `1, 2` admit
multiplicities for which the multiplied-out identity holds at every challenge. -/
example : ∃ m : Fin 2 → ZMod 5, crossPoly univ (![1, 2, 1] : Fin 3 → ZMod 5) 1 univ ![1, 2] m = 0
    ∧ ∀ β, ClearedIdentity 1 (![1, 2, 1] : Fin 3 → ZMod 5) ![1, 2] m β :=
  exists_multiplicities 1 _ _ (fun j _ => by revert j; decide)

/-- **Haböck's set-inclusion lemma as an equivalence**, on paper's data: for `f : Fin N → K` and
`t : Fin M → K` over a field of characteristic `0` or greater than `N`, every `f j` is a table value
if and only if some `m : Fin M → K` gives `∑_j 1/(X + f j) = ∑_i m i/(X + t i)` in `K(X)`. -/
theorem subset_table_iff_exists_ratFunc_eq {N M : ℕ} (p : ℕ) [CharP K p] (hp : p = 0 ∨ N < p)
    (f : Fin N → K) (t : Fin M → K) :
    (∀ j, ∃ i, t i = f j) ↔
      ∃ m : Fin M → K, (∑ j, (RatFunc.X + RatFunc.C (f j))⁻¹ : RatFunc K)
        = ∑ i, RatFunc.C (m i) / (RatFunc.X + RatFunc.C (t i)) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_multiplicities_ratFunc (fun _ => 1) f t (fun j _ => h j)
    exact ⟨m, by simpa using hm⟩
  · rintro ⟨m, hm⟩
    exact subset_table_of_ratFunc_eq p hp hm

/-! ## 6. The running sum: telescoping, and the row identities of the argument -/

/-- **Telescoping.**  A running sum `φ` that starts at `0`, grows by `term i` on each of the rows
`i < u` and ends at `0` on row `u` forces the row terms to sum to zero.
(Rows `0 … u` are consecutive natural numbers: no wrap-around of the evaluation domain is involved.) -/
theorem sum_eq_zero_of_running_sum {G : Type*} [AddCommGroup G] {u : ℕ} (φ term : ℕ → G)
    (h0 : φ 0 = 0) (hstep : ∀ i < u, φ (i + 1) - φ i = term i) (hlast : φ u = 0) :
    ∑ i ∈ range u, term i = 0 :=
  calc ∑ i ∈ range u, term i = ∑ i ∈ range u, (φ (i + 1) - φ i) :=
        sum_congr rfl fun i hi => (hstep i (mem_range.1 hi)).symm
    _ = φ u - φ 0 := sum_range_sub φ u
    _ = 0 := by rw [h0, hlast, sub_zero]

/-- Telescoping, non-vacuity: over `ZMod 5` the running sum `0, 2, 0` with row terms `2, 3`. -/
example : ∑ i ∈ range 2, (fun i : ℕ => if i = 0 then (2 : ZMod 5) else 3) i = 0 :=
  sum_eq_zero_of_running_sum (u := 2) (fun i => if i = 1 then (2 : ZMod 5) else 0) _
    (by decide) (by decide) (by decide)

/-- **The helper identity determines the helper value.**  If `h * ∏_j g j = ∑_j ∏_{k ≠ j} g k` and
no factor `g j` vanishes, then `h = ∑_j 1 / g j`.  (With a vanishing factor the identity says
nothing about `h`, or is unsatisfiable: this is the pole case.) -/
theorem helper_eq_sum_inv {J : Type*} [DecidableEq J] (S : Finset J) (g : J → K) (h : K)
    (hne : ∀ j ∈ S, g j ≠ 0)
    (hH : h * ∏ j ∈ S, g j = ∑ j ∈ S, ∏ k ∈ S.erase j, g k) : h = ∑ j ∈ S, (g j)⁻¹ := by
  have hprod : ∏ j ∈ S, g j ≠ 0 := prod_ne_zero_iff.2 hne
  have e : ∑ j ∈ S, ∏ k ∈ S.erase j, g k = (∑ j ∈ S, (g j)⁻¹) * ∏ j ∈ S, g j := by
    rw [sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_prod_erase S g hj, ← mul_assoc, inv_mul_cancel₀ (hne j hj), one_mul]
  rw [e] at hH
  exact mul_right_cancel₀ hprod hH

/-- **From the row identities to the identity between sums of fractions.**  Rows `i < u`, `J`
parallel lookups per row (one chunk).  If the boundary identities `Z 0 = 0 = Z u`, the helper
identity and the accumulator identity hold on the rows `i < u`, in their multiplied-out form, and
`β` is not a pole of a row with non-zero selector nor of a table row, then
`∑_i ∑_j s i / (β + f i j) = ∑_i m i / (β + t i)`. -/
theorem sum_fractions_eq_of_rows {J : Type*} [Fintype J] [DecidableEq J] {u : ℕ}
    (Z h s t m : ℕ → K) (f : ℕ → J → K) (β : K)
    (hB0 : Z 0 = 0) (hBu : Z u = 0)
    (hH : ∀ i < u, h i * ∏ j, (β + f i j) = ∑ j, ∏ k ∈ univ.erase j, (β + f i k))
    (hA : ∀ i < u, (Z (i + 1) - Z i - s i * h i) * (β + t i) + m i = 0)
    (hf : ∀ i < u, s i ≠ 0 → ∀ j, β + f i j ≠ 0)
    (ht : ∀ i < u, β + t i ≠ 0) :
    ∑ i ∈ range u, ∑ j, s i / (β + f i j) = ∑ i ∈ range u, m i / (β + t i) := by
  have hstep : ∀ i < u, Z (i + 1) - Z i = ∑ j, s i / (β + f i j) - m i / (β + t i) := by
    intro i hi
    have e : ∑ j, s i / (β + f i j) = s i * h i := by
      by_cases hsi : s i = 0
      · simp [hsi]
      · rw [helper_eq_sum_inv univ (fun j => β + f i j) (h i) (fun j _ => hf i hi hsi j) (hH i hi),
          mul_sum]
        exact sum_congr rfl fun j _ => div_eq_mul_inv _ _
    have hA' := hA i hi
    have ht' := ht i hi
    rw [e]
    field_simp
    linear_combination hA'
  have := sum_eq_zero_of_running_sum Z _ hB0 hstep hBu
  rwa [sum_sub_distrib, sub_eq_zero] at this

/-- Row identities, non-vacuity: over `ZMod 5`, one row, lookup `1`, table `1`, multiplicity `1`,
selector `1`, challenge `0`: the helper `1` and the running sum `0` satisfy all the row identities. -/
example : ∃ Z h : ℕ → ZMod 5, Z 0 = 0 ∧ Z 1 = 0 ∧
    (∀ i < 1, h i * ∏ j : Fin 1, ((0 : ZMod 5) + (![1] : Fin 1 → ZMod 5) j)
      = ∑ j : Fin 1, ∏ k ∈ univ.erase j, ((0 : ZMod 5) + (![1] : Fin 1 → ZMod 5) k)) ∧
    (∀ i < 1, (Z (i + 1) - Z i - 1 * h i) * ((0 : ZMod 5) + 1) + 1 = 0) :=
  ⟨fun _ => 0, fun _ => 1, by decide⟩

/-- The net weights differ at a selected value outside the table, for rows and table rows ranging
over finite sets.  (Same proof as `netWeight_ne_of_not_mem`; this is the form the row-level
statement uses, with `S` a set of pairs (row, lookup).) -/
theorem netWeight_ne_of_not_mem_finset (S : Finset ι) (T : Finset κ) {s f : ι → K} {t : κ → K}
    (m : κ → K) (hs : ∀ j ∈ S, s j = 0 ∨ s j = 1)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ #S → (n : K) ≠ 0)
    {j₀ : ι} (hjS : j₀ ∈ S) (hj₀ : s j₀ = 1) (hnot : ∀ i ∈ T, t i ≠ f j₀) :
    ∑ j ∈ S with f j = f j₀, s j ≠ ∑ i ∈ T with t i = f j₀, m i := by
  have e2 : (T.filter fun i => t i = f j₀) = ∅ := filter_eq_empty_iff.2 fun i hi => hnot i hi
  have e1 : ∑ k ∈ S with f k = f j₀, s k
      = ((#((S.filter fun k => f k = f j₀).filter fun k => s k = 1) : ℕ) : K) := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun k hk => ?_
    rcases hs k (mem_of_mem_filter k hk) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [e1, e2, sum_empty]
  exact hchar _ (card_pos.2 ⟨j₀, by simp [hjS, hj₀]⟩)
    (card_le_card ((filter_subset _ _).trans (filter_subset _ _)))

/-- **Row-level soundness of the lookup, after the challenge `θ`** (one chunk of `J` lookups per
row, rows `i < u`).  If the selector is boolean, `u * #J` is below the characteristic, and some
selected looked-up value is not a table value, then for every `m` all `β` outside a set of at most
`2 * (u * #J + u) - 1` values admit NO helper column `h` and NO running sum `Z` satisfying the
boundary, helper and accumulator identities on the rows `i < u`. -/
theorem rows_unsat_outside_bad {J : Type*} [Fintype J] [DecidableEq J] {u : ℕ}
    (s t : ℕ → K) (f : ℕ → J → K) (m : ℕ → K)
    (hs : ∀ i < u, s i = 0 ∨ s i = 1)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ u * Fintype.card J → (n : K) ≠ 0)
    {i₀ : ℕ} (hi₀ : i₀ < u) (hsel : s i₀ = 1) {j₀ : J} (hnot : ∀ i < u, t i ≠ f i₀ j₀) :
    ∃ Bad : Finset K, #Bad ≤ 2 * (u * Fintype.card J + u) - 1 ∧
      ∀ β ∉ Bad, ¬ ∃ Z h : ℕ → K,
        Z 0 = 0 ∧ Z u = 0 ∧
        (∀ i < u, h i * ∏ j, (β + f i j) = ∑ j, ∏ k ∈ univ.erase j, (β + f i k)) ∧
        (∀ i < u, (Z (i + 1) - Z i - s i * h i) * (β + t i) + m i = 0) := by
  set S : Finset (ℕ × J) := range u ×ˢ univ with hS
  have hScard : #S = u * Fintype.card J := by rw [hS, card_product, card_range, card_univ]
  have hv := netWeight_ne_of_not_mem_finset S (range u) (s := fun q => s q.1)
    (f := fun q => f q.1 q.2) (t := t) m
    (fun q hq => hs q.1 (mem_range.1 (mem_product.1 hq).1))
    (fun n h0 hn => hchar n h0 (hScard ▸ hn))
    (j₀ := (i₀, j₀)) (mem_product.2 ⟨mem_range.2 hi₀, mem_univ _⟩) hsel
    (fun i hi => hnot i (mem_range.1 hi))
  obtain ⟨Bad, hcard, hBad⟩ := exists_bad_finset S (fun q => f q.1 q.2) (fun q => s q.1)
    (range u) t m (f i₀ j₀) hv
  refine ⟨Bad, ?_, fun β hβ => ?_⟩
  · have h1 : #(S.image (fun q => f q.1 q.2) ∪ (range u).image t) ≤ u * Fintype.card J + u :=
      (card_union_le _ _).trans
        (add_le_add (card_image_le.trans (le_of_eq hScard))
          (card_image_le.trans (le_of_eq (card_range u))))
    omega
  · rintro ⟨Z, h, hB0, hBu, hH, hA⟩
    obtain ⟨h1, h2, h3⟩ := hBad β hβ
    refine h3 ?_
    have := sum_fractions_eq_of_rows Z h s t m f β hB0 hBu hH hA
      (fun i hi _ j => h1 (i, j) (mem_product.2 ⟨mem_range.2 hi, mem_univ _⟩))
      (fun i hi => h2 i (mem_range.2 hi))
    rw [hS, sum_product]
    exact this

/-- Row-level soundness applied: over `ZMod 5`, one row looking up `3` in the table `1`; whatever
`m`, at most `2 * (1 * 1 + 1) - 1 = 3` challenges admit a helper and a running sum. -/
example (m : ℕ → ZMod 5) : ∃ Bad : Finset (ZMod 5), #Bad ≤ 3 ∧
    ∀ β ∉ Bad, ¬ ∃ Z h : ℕ → ZMod 5, Z 0 = 0 ∧ Z 1 = 0 ∧
      (∀ i < 1, h i * ∏ _j : Fin 1, (β + 3) = ∑ j : Fin 1, ∏ _k ∈ univ.erase j, (β + 3)) ∧
      (∀ i < 1, (Z (i + 1) - Z i - 1 * h i) * (β + 1) + m i = 0) :=
  rows_unsat_outside_bad (J := Fin 1) (u := 1) (fun _ => 1) (fun _ => 1) (fun _ _ => 3) m
    (fun _ _ => Or.inr rfl)
    (fun n h0 hn => natCast_ne_zero_of_charP 5 (N := 1) (Or.inr (by norm_num)) n h0 (by simpa using hn))
    (i₀ := 0) (by norm_num) rfl (j₀ := 0) (fun _ _ => by decide)

/-! ## 7. Axiom audit -/

#print axioms netWeight_eq_of_crossPoly_eq_zero
#print axioms crossPoly_eq_zero_iff_netWeight
#print axioms subset_table_of_ratFunc_eq
#print axioms subset_table_iff_exists_ratFunc_eq
#print axioms card_clearedIdentity_le
#print axioms exists_bad_finset_of_not_mem
#print axioms exists_multiplicities
#print axioms eval_crossPoly_neg_left
#print axioms rows_unsat_outside_bad

end LogUpCore
