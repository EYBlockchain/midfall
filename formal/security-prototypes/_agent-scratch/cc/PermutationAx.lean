/-
Counting core, part 2 (prototype): the two-variable statements of the permutation argument.

Item 3 of the prototype brief:

* two-variable counting on `S × S'` through Mathlib's Schwartz-Zippel
  (`MvPolynomial.schwartz_zippel_sum_degreeOf`, `MvPolynomial.schwartz_zippel_totalDegree`);
* the grand-product core: if `∏ (v_i + β s_i + γ)` and `∏ (v'_i + β s'_i + γ)` agree on more than
  the stated number of `(β, γ) ∈ S × S'`, the two multisets of pairs are equal;
* the combinatorial step: distinct labels and equal multisets force the copy constraints.

All statements are counts over arbitrary finite sets `S`, `S'` (truncated challenges).

Self-contained: imports Mathlib only.  Compile with
`cd formal && lake env lean security-prototypes/counting-core/Permutation.lean`.
-/
import Mathlib

open MvPolynomial

namespace CountingCore

/-! ## Two-variable counting -/

section TwoVariable

variable {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]

omit [IsDomain K] in
/-- The pairs `(β, γ) ∈ S × S'` at which `P` vanishes are no more than the points of the
product `Fintype.piFinset ![S, S']` at which it vanishes: the bridge to Mathlib's statement. -/
theorem card_filter_product_le_card_filter_piFinset (P : MvPolynomial (Fin 2) K)
    (S S' : Finset K) :
    ((S ×ˢ S').filter fun bg : K × K => MvPolynomial.eval ![bg.1, bg.2] P = 0).card
      ≤ ((Fintype.piFinset fun i : Fin 2 => (![S, S'] : Fin 2 → Finset K) i).filter
          fun x => MvPolynomial.eval x P = 0).card := by
  apply Finset.card_le_card_of_injOn (fun bg : K × K => ![bg.1, bg.2])
  · intro bg hbg
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hbg
    rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨?_, hbg.2⟩
    intro i
    fin_cases i
    · simpa using hbg.1.1
    · simpa using hbg.1.2
  · intro a _ b _ hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext h0 h1

/-- Two-variable counting, per-variable degrees: a non-zero `P` in two variables vanishes on at
most `degreeOf 0 P * #S' + degreeOf 1 P * #S` of the pairs `(β, γ) ∈ S × S'`. -/
theorem card_filter_eval₂_eq_zero_le {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0)
    (S S' : Finset K) :
    ((S ×ˢ S').filter fun bg : K × K => MvPolynomial.eval ![bg.1, bg.2] P = 0).card
      ≤ P.degreeOf 0 * S'.card + P.degreeOf 1 * S.card := by
  rcases Nat.eq_zero_or_pos S.card with hS | hS
  · have hS0 : S = ∅ := Finset.card_eq_zero.1 hS
    subst hS0
    simp
  rcases Nat.eq_zero_or_pos S'.card with hS' | hS'
  · have hS0 : S' = ∅ := Finset.card_eq_zero.1 hS'
    subst hS0
    simp
  refine (card_filter_product_le_card_filter_piFinset P S S').trans ?_
  have hsz := MvPolynomial.schwartz_zippel_sum_degreeOf hP ![S, S']
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    at hsz
  have hS1 : (0 : ℚ≥0) < (S.card : ℚ≥0) := by exact_mod_cast hS
  have hS1' : (0 : ℚ≥0) < (S'.card : ℚ≥0) := by exact_mod_cast hS'
  rw [div_le_iff₀ (mul_pos hS1 hS1')] at hsz
  have hcast : (((Fintype.piFinset fun i : Fin 2 => (![S, S'] : Fin 2 → Finset K) i).filter
      fun x => MvPolynomial.eval x P = 0).card : ℚ≥0)
        ≤ ((P.degreeOf 0 * S'.card + P.degreeOf 1 * S.card : ℕ) : ℚ≥0) := by
    refine hsz.trans (le_of_eq ?_)
    push_cast
    field_simp
  exact_mod_cast hcast

/-- Two-variable counting with degree bounds `d₀`, `d₁` on the two variables: at most
`d₀ * #S' + d₁ * #S` bad pairs. This is the form with the "stated number" as a parameter. -/
theorem card_filter_eval₂_eq_zero_le_of_degreeOf_le {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0)
    {d₀ d₁ : ℕ} (h₀ : P.degreeOf 0 ≤ d₀) (h₁ : P.degreeOf 1 ≤ d₁) (S S' : Finset K) :
    ((S ×ˢ S').filter fun bg : K × K => MvPolynomial.eval ![bg.1, bg.2] P = 0).card
      ≤ d₀ * S'.card + d₁ * S.card :=
  (card_filter_eval₂_eq_zero_le hP S S').trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ h₀) (Nat.mul_le_mul_right _ h₁))

/-- Two-variable counting, total degree, both challenges from the same set `S`: a non-zero `P`
of total degree at most `d` vanishes on at most `d * #S` of the `#S ^ 2` pairs. -/
theorem card_filter_eval₂_eq_zero_le_of_totalDegree_le {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0)
    {d : ℕ} (hd : P.totalDegree ≤ d) (S : Finset K) :
    ((S ×ˢ S).filter fun bg : K × K => MvPolynomial.eval ![bg.1, bg.2] P = 0).card
      ≤ d * S.card := by
  rcases Nat.eq_zero_or_pos S.card with hS | hS
  · have hS0 : S = ∅ := Finset.card_eq_zero.1 hS
    subst hS0
    simp
  have hbridge := card_filter_product_le_card_filter_piFinset P S S
  have hpi : (Fintype.piFinset fun i : Fin 2 => (![S, S] : Fin 2 → Finset K) i)
      = Fintype.piFinset fun _ : Fin 2 => S := by
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [hpi] at hbridge
  refine hbridge.trans ?_
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hP S
  have hS1 : (0 : ℚ≥0) < (S.card : ℚ≥0) := by exact_mod_cast hS
  rw [div_le_iff₀ (pow_pos hS1 2)] at hsz
  have hcast : (((Fintype.piFinset fun _ : Fin 2 => S).filter
      fun x => MvPolynomial.eval x P = 0).card : ℚ≥0) ≤ ((d * S.card : ℕ) : ℚ≥0) := by
    refine hsz.trans ?_
    push_cast
    have hd' : (P.totalDegree : ℚ≥0) ≤ (d : ℚ≥0) := by exact_mod_cast hd
    calc (P.totalDegree : ℚ≥0) / S.card * (S.card : ℚ≥0) ^ 2
        = P.totalDegree * S.card := by field_simp
      _ ≤ d * S.card := by gcongr
  exact_mod_cast hcast

end TwoVariable

/-! ## The grand-product core -/

section GrandProduct

variable {K : Type*} [Field K]

/-- The fingerprint of a multiset of pairs `(v, s)`: the polynomial `∏ (v + s * β + γ)` in the
two variables `β = X 0` and `γ = X 1`. Its values are the grand products the verifier compares. -/
noncomputable def fingerprint (M : Multiset (K × K)) : MvPolynomial (Fin 2) K :=
  (M.map fun p => C p.1 + C p.2 * X 0 + X 1).prod

/-- Evaluating the fingerprint at `(β, γ)` gives the product `∏ (v + β * s + γ)` over the pairs.
This is the bridge from the verifier's field products to the polynomial. -/
theorem eval_fingerprint (M : Multiset (K × K)) (β γ : K) :
    MvPolynomial.eval ![β, γ] (fingerprint M) = (M.map fun p => p.1 + β * p.2 + γ).prod := by
  unfold fingerprint
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro p _
  simp [mul_comm]

/-- The fingerprint has total degree at most the number of pairs.
Each factor `v + s * β + γ` has total degree at most one. -/
theorem totalDegree_fingerprint_le (M : Multiset (K × K)) :
    (fingerprint M).totalDegree ≤ M.card := by
  unfold fingerprint
  refine (totalDegree_multiset_prod _).trans ?_
  rw [Multiset.map_map]
  have h := Multiset.sum_le_card_nsmul
    (M.map ((fun q : MvPolynomial (Fin 2) K => q.totalDegree) ∘
      fun p : K × K => C p.1 + C p.2 * X 0 + X 1)) 1 ?_
  · simpa using h
  · intro x hx
    obtain ⟨p, _, rfl⟩ := Multiset.mem_map.1 hx
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · simp
    · exact (totalDegree_mul _ _).trans (by simp)
    · simp

/-- The ring map to polynomials in `γ` over polynomials in `β`, sending `X 0` to the constant
`β` and `X 1` to the outer variable. It turns the fingerprint into a product of `γ - root`. -/
noncomputable def toBivar : MvPolynomial (Fin 2) K →+* Polynomial (Polynomial K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C Polynomial.X, Polynomial.X]

/-- The root in `γ` of the factor of a pair `(v, s)`: the polynomial `-(v + s * β)` in `β`.
Distinct pairs have distinct roots, which is why the fingerprint determines the multiset. -/
noncomputable def pairRoot (p : K × K) : Polynomial K :=
  -(Polynomial.C p.1 + Polynomial.C p.2 * Polynomial.X)

/-- Distinct pairs `(v, s)` give distinct roots `-(v + s * β)`.
Read off the coefficients of degree `0` and `1`. -/
theorem pairRoot_injective : Function.Injective (pairRoot (K := K)) := by
  intro p q h
  unfold pairRoot at h
  have h0 := congrArg (fun f : Polynomial K => f.coeff 0) h
  have h1 := congrArg (fun f : Polynomial K => f.coeff 1) h
  simp at h0 h1
  exact Prod.ext h0 h1

/-- Under `toBivar` the fingerprint is `∏ (γ - root)` over the roots of the pairs: the shape of
`Polynomial.ofMultiset`, whose injectivity Mathlib proves over any domain (here `K[β]`). -/
theorem toBivar_fingerprint (M : Multiset (K × K)) :
    toBivar (fingerprint M) = Polynomial.ofMultiset (M.map pairRoot) := by
  unfold fingerprint
  rw [Polynomial.ofMultiset_apply, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro p _
  simp [toBivar, pairRoot]
  ring

/-- The fingerprint determines the multiset of pairs: equal fingerprint polynomials come from
equal multisets. This is unique factorisation into the linear factors `γ + (v + s * β)`. -/
theorem fingerprint_injective : Function.Injective (fingerprint (K := K)) := by
  intro M M' h
  have h' := congrArg toBivar h
  rw [toBivar_fingerprint, toBivar_fingerprint] at h'
  exact Multiset.map_injective pairRoot_injective
    (Polynomial.ofMultiset_injective (R := Polynomial K) h')

/-- The fingerprint is never the zero polynomial: it is monic in `γ`.
Needed for the case where the last value of the grand product is `0`. -/
theorem fingerprint_ne_zero (M : Multiset (K × K)) : fingerprint M ≠ 0 := by
  intro h
  have h' := congrArg toBivar h
  rw [toBivar_fingerprint, map_zero, Polynomial.ofMultiset_apply] at h'
  exact (Polynomial.monic_multisetProd_X_sub_C (M.map pairRoot)).ne_zero h'

variable [DecidableEq K]

/-- Grand-product core, counting form: for two different multisets of at most `N` pairs, the
products `∏ (v + β s + γ)` agree on at most `N * #S' + N * #S` pairs `(β, γ) ∈ S × S'`. -/
theorem card_filter_prod_eq_le_of_ne {M M' : Multiset (K × K)} (hne : M ≠ M') {N : ℕ}
    (hM : M.card ≤ N) (hM' : M'.card ≤ N) (S S' : Finset K) :
    ((S ×ˢ S').filter fun bg : K × K =>
        (M.map fun p => p.1 + bg.1 * p.2 + bg.2).prod
          = (M'.map fun p => p.1 + bg.1 * p.2 + bg.2).prod).card
      ≤ N * S'.card + N * S.card := by
  have hP : fingerprint M - fingerprint M' ≠ 0 :=
    sub_ne_zero.2 fun h => hne (fingerprint_injective h)
  have htot : (fingerprint M - fingerprint M').totalDegree ≤ N :=
    (totalDegree_sub _ _).trans
      (max_le ((totalDegree_fingerprint_le M).trans hM) ((totalDegree_fingerprint_le M').trans hM'))
  have h := card_filter_eval₂_eq_zero_le_of_degreeOf_le hP
    ((degreeOf_le_totalDegree _ 0).trans htot) ((degreeOf_le_totalDegree _ 1).trans htot) S S'
  refine le_trans (le_of_eq ?_) h
  congr 1
  apply Finset.filter_congr
  intro bg _
  rw [map_sub, eval_fingerprint, eval_fingerprint, sub_eq_zero]

/-- Grand-product core, counting form, both challenges from the same set `S`: two different
multisets of at most `N` pairs have equal products on at most `N * #S` of the `#S ^ 2` pairs. -/
theorem card_filter_prod_eq_le_of_ne_same {M M' : Multiset (K × K)} (hne : M ≠ M') {N : ℕ}
    (hM : M.card ≤ N) (hM' : M'.card ≤ N) (S : Finset K) :
    ((S ×ˢ S).filter fun bg : K × K =>
        (M.map fun p => p.1 + bg.1 * p.2 + bg.2).prod
          = (M'.map fun p => p.1 + bg.1 * p.2 + bg.2).prod).card
      ≤ N * S.card := by
  have hP : fingerprint M - fingerprint M' ≠ 0 :=
    sub_ne_zero.2 fun h => hne (fingerprint_injective h)
  have htot : (fingerprint M - fingerprint M').totalDegree ≤ N :=
    (totalDegree_sub _ _).trans
      (max_le ((totalDegree_fingerprint_le M).trans hM) ((totalDegree_fingerprint_le M').trans hM'))
  have h := card_filter_eval₂_eq_zero_le_of_totalDegree_le hP htot S
  refine le_trans (le_of_eq ?_) h
  congr 1
  apply Finset.filter_congr
  intro bg _
  rw [map_sub, eval_fingerprint, eval_fingerprint, sub_eq_zero]

/-- Grand-product core: if the two products agree on MORE than `N * #S' + N * #S` pairs
`(β, γ) ∈ S × S'`, the two multisets of (at most `N`) pairs are equal. -/
theorem multiset_eq_of_lt_card_filter_prod_eq {M M' : Multiset (K × K)} {N : ℕ}
    (hM : M.card ≤ N) (hM' : M'.card ≤ N) (S S' : Finset K)
    (h : N * S'.card + N * S.card <
      ((S ×ˢ S').filter fun bg : K × K =>
        (M.map fun p => p.1 + bg.1 * p.2 + bg.2).prod
          = (M'.map fun p => p.1 + bg.1 * p.2 + bg.2).prod).card) :
    M = M' := by
  by_contra hne
  exact absurd (card_filter_prod_eq_le_of_ne hne hM hM' S S') (not_le.2 h)

/-- The case of a vanishing product: the pairs `(β, γ) ∈ S × S'` at which `∏ (v + β s + γ) = 0`
are at most `N * #S' + N * #S`. Used when the last grand-product value is allowed to be `0`. -/
theorem card_filter_prod_eq_zero_le (M : Multiset (K × K)) {N : ℕ} (hM : M.card ≤ N)
    (S S' : Finset K) :
    ((S ×ˢ S').filter fun bg : K × K =>
        (M.map fun p => p.1 + bg.1 * p.2 + bg.2).prod = 0).card
      ≤ N * S'.card + N * S.card := by
  have htot : (fingerprint M).totalDegree ≤ N := (totalDegree_fingerprint_le M).trans hM
  have h := card_filter_eval₂_eq_zero_le_of_degreeOf_le (fingerprint_ne_zero M)
    ((degreeOf_le_totalDegree _ 0).trans htot) ((degreeOf_le_totalDegree _ 1).trans htot) S S'
  refine le_trans (le_of_eq ?_) h
  congr 1
  apply Finset.filter_congr
  intro bg _
  rw [eval_fingerprint]

/-- The case of a vanishing product, both challenges from the same set `S`: at most `N * #S` of
the `#S ^ 2` pairs make `∏ (v + β s + γ)` vanish. -/
theorem card_filter_prod_eq_zero_le_same (M : Multiset (K × K)) {N : ℕ} (hM : M.card ≤ N)
    (S : Finset K) :
    ((S ×ˢ S).filter fun bg : K × K =>
        (M.map fun p => p.1 + bg.1 * p.2 + bg.2).prod = 0).card ≤ N * S.card := by
  have htot : (fingerprint M).totalDegree ≤ N := (totalDegree_fingerprint_le M).trans hM
  have h := card_filter_eval₂_eq_zero_le_of_totalDegree_le (fingerprint_ne_zero M) htot S
  refine le_trans (le_of_eq ?_) h
  congr 1
  apply Finset.filter_congr
  intro bg _
  rw [eval_fingerprint]

/-- The event left by a grand product that may end at `0` or `1` (the halo2 end rule): for two
different multisets of at most `N` pairs, at most `2 * N * #S` pairs `(β, γ) ∈ S × S` satisfy
"the product of `M` is `0`, or the two products are equal". -/
theorem card_filter_prod_eq_zero_or_prod_eq_le_same {M M' : Multiset (K × K)} (hne : M ≠ M')
    {N : ℕ} (hM : M.card ≤ N) (hM' : M'.card ≤ N) (S : Finset K) :
    ((S ×ˢ S).filter fun bg : K × K =>
        (M.map fun p => p.1 + bg.1 * p.2 + bg.2).prod = 0 ∨
        (M.map fun p => p.1 + bg.1 * p.2 + bg.2).prod
          = (M'.map fun p => p.1 + bg.1 * p.2 + bg.2).prod).card ≤ 2 * N * S.card := by
  rw [Finset.filter_or, two_mul, add_mul]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (card_filter_prod_eq_zero_le_same M hM S)
      (card_filter_prod_eq_le_of_ne_same hne hM hM' S))

/-- Grand-product core for two families indexed by a finite type `ι`: if `∏ i, (v i + β s i + γ)`
and `∏ i, (v' i + β s' i + γ)` agree on more than `#ι * #S' + #ι * #S` pairs, the multisets of
pairs `(v i, s i)` and `(v' i, s' i)` are equal. -/
theorem multiset_pairs_eq_of_lt_card_filter_prod_eq {ι : Type*} [Fintype ι]
    (v s v' s' : ι → K) (S S' : Finset K)
    (h : Fintype.card ι * S'.card + Fintype.card ι * S.card <
      ((S ×ˢ S').filter fun bg : K × K =>
        ∏ i, (v i + bg.1 * s i + bg.2) = ∏ i, (v' i + bg.1 * s' i + bg.2)).card) :
    (Finset.univ.val.map fun i => (v i, s i)) = Finset.univ.val.map fun i => (v' i, s' i) := by
  apply multiset_eq_of_lt_card_filter_prod_eq (N := Fintype.card ι) (by simp) (by simp) S S'
  refine lt_of_lt_of_eq h ?_
  congr 1
  apply Finset.filter_congr
  intro bg _
  rw [Multiset.map_map, Multiset.map_map]
  rfl

end GrandProduct

/-! ## The combinatorial step: copy constraints -/

section CopyConstraints

/-- Copy constraints: if the labels `s i` are pairwise distinct and the multiset of pairs
`(v i, s i)` equals that of `(v i, s (σ i))`, then `v i = v (σ i)` for every `i`.
(`σ` is any map of the index type; a permutation is the case of interest.) -/
theorem copy_constraints_of_multiset_eq {ι V L : Type*} [Fintype ι] (v : ι → V) (s : ι → L)
    (hs : Function.Injective s) (σ : ι → ι)
    (h : (Finset.univ.val.map fun i => (v i, s i))
      = Finset.univ.val.map fun i => (v i, s (σ i))) :
    ∀ i, v i = v (σ i) := by
  intro i
  have hmem : (v i, s (σ i)) ∈ (Finset.univ : Finset ι).val.map fun i => (v i, s (σ i)) :=
    Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩
  rw [← h, Multiset.mem_map] at hmem
  obtain ⟨j, _, hj⟩ := hmem
  have h1 : v j = v i := (Prod.ext_iff.1 hj).1
  have h2 : j = σ i := hs (Prod.ext_iff.1 hj).2
  rw [← h2, h1]

/-- The permutation argument end to end, as a count: with pairwise distinct labels `s i`, if
`∏ i, (v i + β s i + γ)` and `∏ i, (v i + β s (σ i) + γ)` agree on more than `#ι * #S' + #ι * #S`
pairs `(β, γ) ∈ S × S'`, every copy constraint `v i = v (σ i)` holds. -/
theorem copy_constraints_of_lt_card_filter_prod_eq {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] (v s : ι → K) (hs : Function.Injective s) (σ : ι → ι) (S S' : Finset K)
    (h : Fintype.card ι * S'.card + Fintype.card ι * S.card <
      ((S ×ˢ S').filter fun bg : K × K =>
        ∏ i, (v i + bg.1 * s i + bg.2) = ∏ i, (v i + bg.1 * s (σ i) + bg.2)).card) :
    ∀ i, v i = v (σ i) :=
  copy_constraints_of_multiset_eq v s hs σ
    (multiset_pairs_eq_of_lt_card_filter_prod_eq v s v (fun i => s (σ i)) S S' h)

/-- The permutation argument with the halo2 end rule, as a count over `S × S`: with pairwise
distinct labels, if MORE than `2 * #ι * #S` pairs `(β, γ)` satisfy "the product on the labels
`s i` is `0`, or it equals the product on the labels `s (σ i)`", every copy constraint holds. -/
theorem copy_constraints_of_lt_card_filter_zero_or_eq {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] (v s : ι → K) (hs : Function.Injective s) (σ : ι → ι) (S : Finset K)
    (h : 2 * Fintype.card ι * S.card <
      ((S ×ˢ S).filter fun bg : K × K =>
        ∏ i, (v i + bg.1 * s i + bg.2) = 0 ∨
        ∏ i, (v i + bg.1 * s i + bg.2) = ∏ i, (v i + bg.1 * s (σ i) + bg.2)).card) :
    ∀ i, v i = v (σ i) := by
  apply copy_constraints_of_multiset_eq v s hs σ
  by_contra hne
  have hbound := card_filter_prod_eq_zero_or_prod_eq_le_same hne (N := Fintype.card ι)
    (by simp) (by simp) S
  refine absurd hbound (not_le.2 (lt_of_lt_of_eq h ?_))
  congr 1
  apply Finset.filter_congr
  intro bg _
  rw [Multiset.map_map, Multiset.map_map]
  rfl

end CopyConstraints

/-! ## Examples at `ZMod 17` -/

section Examples

instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- Two-variable counting is not vacuous: `P = X 0 - X 1` (that is `β - γ`) is non-zero with total
degree `1`, so it vanishes on at most `1 * 17 = 17` of the `289` pairs (and it does on the diagonal). -/
example : (((Finset.univ : Finset (ZMod 17)) ×ˢ (Finset.univ : Finset (ZMod 17))).filter
    fun bg : ZMod 17 × ZMod 17 =>
      MvPolynomial.eval ![bg.1, bg.2] (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 17)) = 0).card
      ≤ 1 * (Finset.univ : Finset (ZMod 17)).card := by
  apply card_filter_eval₂_eq_zero_le_of_totalDegree_le
  · intro h
    have h1 := congrArg (MvPolynomial.eval ![(1 : ZMod 17), 0]) h
    simp at h1
  · exact (totalDegree_sub _ _).trans (by simp)

/-- The hypotheses of the end-to-end statement can hold together: two cells with the same value
`3`, labels `1 ≠ 2`, and `σ` the swap. The products agree on all `289 > 2 * 17 + 2 * 17` pairs,
and the conclusion is the copy constraint `v 0 = v 1`. -/
example : ∀ i : Fin 2, (![3, 3] : Fin 2 → ZMod 17) i
    = (![3, 3] : Fin 2 → ZMod 17) (Equiv.swap 0 1 i) := by
  apply copy_constraints_of_lt_card_filter_prod_eq (![3, 3] : Fin 2 → ZMod 17)
    (![1, 2] : Fin 2 → ZMod 17) (by decide) (Equiv.swap 0 1) Finset.univ Finset.univ
  rw [Finset.filter_true_of_mem]
  · simp
  · intro bg _
    simp [Fin.prod_univ_two]
    ring

/-- The conclusion is not trivial: with values `3 ≠ 5` in the two cells the multisets of pairs
differ, so the products agree on at most `2 * 17 + 2 * 17 = 68` of the `289` pairs
(in fact exactly on the `17` pairs with `β = 0`). -/
example : (((Finset.univ : Finset (ZMod 17)) ×ˢ (Finset.univ : Finset (ZMod 17))).filter
    fun bg : ZMod 17 × ZMod 17 =>
      (({(3, 1), (5, 2)} : Multiset (ZMod 17 × ZMod 17)).map
          fun p => p.1 + bg.1 * p.2 + bg.2).prod
        = (({(3, 2), (5, 1)} : Multiset (ZMod 17 × ZMod 17)).map
          fun p => p.1 + bg.1 * p.2 + bg.2).prod).card ≤ 2 * 17 + 2 * 17 := by
  have h := card_filter_prod_eq_le_of_ne
    (M := ({(3, 1), (5, 2)} : Multiset (ZMod 17 × ZMod 17)))
    (M' := ({(3, 2), (5, 1)} : Multiset (ZMod 17 × ZMod 17))) (by decide) (N := 2)
    (by simp) (by simp) (Finset.univ : Finset (ZMod 17)) (Finset.univ : Finset (ZMod 17))
  simpa using h

end Examples

end CountingCore
#print axioms CountingCore.card_filter_product_le_card_filter_piFinset
#print axioms CountingCore.card_filter_eval₂_eq_zero_le
#print axioms CountingCore.card_filter_eval₂_eq_zero_le_of_degreeOf_le
#print axioms CountingCore.card_filter_eval₂_eq_zero_le_of_totalDegree_le
#print axioms CountingCore.fingerprint
#print axioms CountingCore.eval_fingerprint
#print axioms CountingCore.totalDegree_fingerprint_le
#print axioms CountingCore.toBivar
#print axioms CountingCore.pairRoot
#print axioms CountingCore.pairRoot_injective
#print axioms CountingCore.toBivar_fingerprint
#print axioms CountingCore.fingerprint_injective
#print axioms CountingCore.fingerprint_ne_zero
#print axioms CountingCore.card_filter_prod_eq_le_of_ne
#print axioms CountingCore.card_filter_prod_eq_le_of_ne_same
#print axioms CountingCore.multiset_eq_of_lt_card_filter_prod_eq
#print axioms CountingCore.card_filter_prod_eq_zero_le
#print axioms CountingCore.card_filter_prod_eq_zero_le_same
#print axioms CountingCore.card_filter_prod_eq_zero_or_prod_eq_le_same
#print axioms CountingCore.multiset_pairs_eq_of_lt_card_filter_prod_eq
#print axioms CountingCore.copy_constraints_of_multiset_eq
#print axioms CountingCore.copy_constraints_of_lt_card_filter_prod_eq
#print axioms CountingCore.copy_constraints_of_lt_card_filter_zero_or_eq
