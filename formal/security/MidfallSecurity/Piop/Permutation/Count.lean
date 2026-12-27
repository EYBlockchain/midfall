import MidfallSecurity.Piop.Permutation.Rows
import ArkLib.Data.Polynomial.PermutationFingerprint

/-!
# The bad challenges of the permutation argument, and its soundness on the rows (crude skeleton)

What this file is: Step 2 of R/02 §4 as counts (decision S3), in two stages, one per challenge
of the hash chain (`β`, then `γ` for a good `β`), and as a joint count over `S × S`.
What it is for: the `β` and `γ` rows of SPEC §6.3 and the permutation disjunct of T3.
Where it sits: imports `Rows.lean` (and through it `Core/Count.lean` for `AtMost`); used by
`Polys.lean`.
Main declarations: `idPoly`, `permPoly`, `badBeta`, `badGamma`, `atMost_badBeta`,
`atMost_badGamma`, `perm_sound_rows`, `card_bad_pairs_le`, `PermutationOk`; auxiliary:
`monic_prod_C_add_X`, `natDegree_prod_C_add_X`, and the two-variable Schwartz-Zippel count
`card_filter_eval₂_eq_zero_le_of_totalDegree_le` (copied from the counting prototype).
How to read it: `v`, `ι`, `τ` are the cell values, labels and key permutation, all fixed before
`β`; `badGamma … β` may depend on `β`. Every bad set carries the conjunct `¬ CopySatisfied`, so
its count holds unconditionally. What it does not do: no probability; no hash.
-/

set_option autoImplicit false

namespace Midfall.Security.Permutation

open Polynomial

variable {F : Type} [Field F] {U : Type} [Fintype U] [DecidableEq U]

/-- The identity side as a polynomial in `γ`: `∏ c, (v c + β · ι c + X)`. -/
noncomputable def idPoly (v ι : U → F) (β : F) : F[X] := ∏ c, (C (v c + β * ι c) + X)

/-- The permuted side as a polynomial in `γ`: `∏ c, (v c + β · ι (τ c) + X)`. -/
noncomputable def permPoly (v ι : U → F) (τ : Equiv.Perm U) (β : F) : F[X] :=
  ∏ c, (C (v c + β * ι (τ c)) + X)

/-- **Bad `β`** (fixed before `β`: `E`, `v`, `ι`, `τ`): a copy constraint fails, yet the two
    sides are the same polynomial in `γ` (SPEC §6.3, row `β`, permutation part). -/
def badBeta (E : List (U × U)) (v ι : U → F) (τ : Equiv.Perm U) : Set F :=
  {β | ¬ CopySatisfied E v ∧ permPoly v ι τ β = idPoly v ι β}

/-- **Bad `γ` for this `β`**: a copy constraint fails, `β` is good, and (★) holds at `(β, γ)`:
    the identity product is zero or the two products agree (SPEC §6.3, row `γ`). -/
def badGamma (E : List (U × U)) (v ι : U → F) (τ : Equiv.Perm U) (β : F) : Set F :=
  {γ | ¬ CopySatisfied E v ∧ permPoly v ι τ β ≠ idPoly v ι β ∧
    ((∏ c, (v c + β * ι c + γ)) = 0 ∨
      (∏ c, (v c + β * ι (τ c) + γ)) = ∏ c, (v c + β * ι c + γ))}

omit [DecidableEq U] in
/-- **A product of monic linear factors `C (a c) + X` is monic** (auxiliary, for
    `atMost_badGamma`: `idPoly` and `permPoly` have this form).
    Proof: `Polynomial.monic_prod_of_monic`, each factor `X + C (a c)` monic. -/
theorem monic_prod_C_add_X (a : U → F) : (∏ c, (C (a c) + X)).Monic :=
  monic_prod_of_monic _ _ fun c _ => by
    rw [add_comm]
    exact monic_X_add_C (a c)

omit [DecidableEq U] in
/-- **A product of `N` monic linear factors has degree `N`** (auxiliary, for `atMost_badGamma`),
    `N` the number of cells.
    Proof: `Polynomial.natDegree_prod_of_monic`, each factor of degree 1. -/
theorem natDegree_prod_C_add_X (a : U → F) :
    (∏ c, (C (a c) + X)).natDegree = Fintype.card U := by
  -- The degree of a product of monic factors is the sum of their degrees, here `N · 1`.
  rw [natDegree_prod_of_monic _ _ fun c _ => by rw [add_comm]; exact monic_X_add_C (a c)]
  simp only [add_comm (C _) X, natDegree_X_add_C, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]

/-- **At most `N - 1` bad `β`**, `N` the number of cells.
    Hypotheses: `hι` labels injective (else `β` cannot separate cells); `hτ` the key joins the
    constraints (else `¬ CopySatisfied` does not give `v ∘ τ ≠ v`).
    Does not say: that `γ` is good. Proof: pick `t` with `v (τ⁻¹ t) ≠ v t`; at
    `γ₀ = -(v t + β ι t)` the identity side vanishes, so some factor `v c - v t + β (ι (τ c) - ι t)`
    of the permuted side does; for `c ≠ τ⁻¹ t` that is one `β` (`AtMost` of a singleton), for
    `c = τ⁻¹ t` none. Union over `univ.erase (τ⁻¹ t)`. -/
theorem atMost_badBeta (E : List (U × U)) (v : U → F) {ι : U → F} (hι : Function.Injective ι)
    {τ : Equiv.Perm U} (hτ : Joins τ E) :
    AtMost (badBeta E v ι τ) (Fintype.card U - 1) := by
  -- Strategy: as in the docstring.
  -- 1. If the copy constraints hold the set is empty. Otherwise `v ∘ τ ≠ v`
  --    (`copySatisfied_of_invariant`), so some cell `c₀` has `v (τ c₀) ≠ v c₀`; put `t = τ c₀`.
  -- 2. (`hsub`) A bad `β` makes the two polynomials in `γ` equal, so their values at
  --    `γ₀ = -(v t + β ι t)` agree; the identity side has the zero factor of `t`, so some factor
  --    of the permuted side vanishes: `(v c - v t) + β (ι (τ c) - ι t) = 0` for some `c`, and
  --    `c ≠ c₀` (for `c = c₀` it reads `v c₀ = v t`).
  -- 3. (`hone`) For `c ≠ c₀`, `ι (τ c) ≠ ι t` (`ι` and `τ` injective), so that affine equation in
  --    `β` has one root.
  -- 4. Union over the `N - 1` cells `c ≠ c₀` (`AtMost.biUnion`).
  classical
  -- Step 1.
  by_cases hcs : CopySatisfied E v
  · exact (atMost_empty _).mono (fun β hβ => (hβ.1 hcs).elim) le_rfl
  have hne : v ∘ τ ≠ v := fun hv => hcs (copySatisfied_of_invariant hτ hv)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, v (τ c₀) ≠ v c₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  -- Step 2.
  have hsub : badBeta E v ι τ ⊆ ⋃ c ∈ (Finset.univ.erase c₀),
      {β : F | (v c - v (τ c₀)) + β * (ι (τ c) - ι (τ c₀)) = 0} := by
    rintro β ⟨-, hβ⟩
    have hev := congrArg (Polynomial.eval (-(v (τ c₀) + β * ι (τ c₀)))) hβ
    simp only [permPoly, idPoly, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X] at hev
    have hid : ∏ c, (v c + β * ι c + -(v (τ c₀) + β * ι (τ c₀))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (τ c₀)) (by ring)
    rw [hid] at hev
    obtain ⟨c, -, hc⟩ := Finset.prod_eq_zero_iff.1 hev
    have hc' : (v c - v (τ c₀)) + β * (ι (τ c) - ι (τ c₀)) = 0 := by linear_combination hc
    have hcne : c ≠ c₀ := by
      rintro rfl
      rw [sub_self, mul_zero, add_zero, sub_eq_zero] at hc'
      exact hc₀ hc'.symm
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨c, Finset.mem_erase.2 ⟨hcne, Finset.mem_univ c⟩, hc'⟩
  -- Step 3.
  have hone : ∀ c ∈ Finset.univ.erase c₀,
      AtMost {β : F | (v c - v (τ c₀)) + β * (ι (τ c) - ι (τ c₀)) = 0} 1 := by
    intro c hc
    have hd : ι (τ c) - ι (τ c₀) ≠ 0 := fun h0 =>
      (Finset.mem_erase.1 hc).1 (τ.injective (hι (sub_eq_zero.1 h0)))
    refine (atMost_singleton (-(v c - v (τ c₀)) / (ι (τ c) - ι (τ c₀)))).mono ?_ le_rfl
    intro β hβ
    rw [Set.mem_ofPred_eq] at hβ
    rw [Set.mem_singleton_iff, eq_div_iff hd]
    linear_combination hβ
  -- Step 4.
  refine (AtMost.biUnion _ hone).mono hsub (le_of_eq ?_)
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]

/-- **At most `2N - 1` bad `γ`** for each `β`.
    Hypotheses: none beyond the definition (the good `β` is a conjunct of the set).
    Does not say: `2N - 2`, which holds (the `γ^(N-1)` coefficients agree) but is not stated.
    Proof: `idPoly` is monic of degree `N` (`monic_prod_of_monic`), `N` roots (`card_roots'`);
    `permPoly - idPoly` is non-zero of degree `< N` (`degree_sub_lt`), `N - 1` roots; union. -/
theorem atMost_badGamma (E : List (U × U)) (v ι : U → F) (τ : Equiv.Perm U) (β : F) :
    AtMost (badGamma E v ι τ β) (2 * Fintype.card U - 1) := by
  -- Strategy: as in the docstring; `eval_prod` links the polynomial to the products.
  -- 1. If the two sides are the same polynomial the set is empty (its second conjunct).
  -- 2. (`hsub`) A bad `γ` is a root of `idPoly` or of `permPoly - idPoly`.
  -- 3. `idPoly` is monic of degree `N` (`monic_prod_C_add_X`, `natDegree_prod_C_add_X`): at most
  --    `N` roots. `permPoly - idPoly` is non-zero, and of degree `< N` since both are monic of
  --    degree `N` (`degree_sub_lt_left`): at most `N - 1` roots.
  -- 4. `AtMost.union`, and `N + (N - 1) ≤ 2 N - 1`.
  classical
  -- Step 1.
  by_cases hpe : permPoly v ι τ β = idPoly v ι β
  · exact (atMost_empty _).mono (fun γ hγ => (hγ.2.1 hpe).elim) le_rfl
  -- Step 2.
  have hsub : badGamma E v ι τ β ⊆ {γ | (idPoly v ι β).eval γ = 0} ∪
      {γ | (permPoly v ι τ β - idPoly v ι β).eval γ = 0} := by
    rintro γ ⟨-, -, hγ | hγ⟩
    · left
      simpa only [Set.mem_ofPred_eq, idPoly, Polynomial.eval_prod, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X] using hγ
    · right
      simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, idPoly, permPoly, Polynomial.eval_prod,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero]
      exact hγ
  -- Step 3.
  have hidM : (idPoly v ι β).Monic := monic_prod_C_add_X fun c => v c + β * ι c
  have hpermM : (permPoly v ι τ β).Monic := monic_prod_C_add_X fun c => v c + β * ι (τ c)
  have hidD : (idPoly v ι β).natDegree = Fintype.card U :=
    natDegree_prod_C_add_X fun c => v c + β * ι c
  have hpermD : (permPoly v ι τ β).natDegree = Fintype.card U :=
    natDegree_prod_C_add_X fun c => v c + β * ι (τ c)
  have hD : permPoly v ι τ β - idPoly v ι β ≠ 0 := sub_ne_zero.2 hpe
  have hlt : (permPoly v ι τ β - idPoly v ι β).degree < (permPoly v ι τ β).degree := by
    refine degree_sub_lt_left ?_ hpermM.ne_zero (hpermM.leadingCoeff.trans hidM.leadingCoeff.symm)
    rw [degree_eq_natDegree hpermM.ne_zero, degree_eq_natDegree hidM.ne_zero, hpermD, hidD]
  have hltN := natDegree_lt_natDegree hD hlt
  rw [hpermD] at hltN
  have h₁ := atMost_roots_of_natDegree_le hidM.ne_zero hidD.le
  have h₂ := atMost_roots_of_natDegree_le hD (show _ ≤ Fintype.card U - 1 by omega)
  -- Step 4.
  exact (h₁.union h₂).mono hsub (by omega)

/-- **Soundness of the permutation argument on the rows** (the permutation disjunct of T3).
    In words: if the row identities hold at `(β, γ)` for some products, then every copy
    constraint holds, or `β` is bad, or `γ` is bad for this `β`.
    Hypotheses: `hK` the sets cover the columns; `hsg` the sigma values are the permuted labels
    on the usable cells (from `KeyOf`). Does not say: anything about rows `≥ u`.
    Proof: `RowIdentities.zero_or_eq`; rewrite `sideProd` as a product over cells
    (`Fintype.prod_prod_type`, `Fin.prod_univ_eq_prod_range`) and `hsg`; case on
    `permPoly = idPoly`. -/
theorem perm_sound_rows {m u ℓ K : ℕ} {ω δ : F} (hK : m ≤ K * ℓ) (τ : Equiv.Perm (Cell m u))
    (E : List (Cell m u × Cell m u)) (v sg : Fin m → ℕ → F)
    (hsg : ∀ c : Cell m u, sg c.1 c.2 = cellLabel δ ω (τ c)) {β γ : F} {Z : ℕ → ℕ → F}
    (h : RowIdentities ℓ m u K v sg (labelFn δ ω) β γ Z) :
    CopySatisfied E (fun c : Cell m u => v c.1 c.2) ∨
      β ∈ badBeta E (fun c : Cell m u => v c.1 c.2) (cellLabel δ ω) τ ∨
      γ ∈ badGamma E (fun c : Cell m u => v c.1 c.2) (cellLabel δ ω) τ β := by
  -- Strategy: as in the docstring.
  -- 1. (`hcells`, `hA`, `hB`) `sideProd` is the product over the cells `Fin m × Fin u`
  --    (`Fintype.prod_prod_type`, `Fin.prod_univ_eq_prod_range`); on the permuted side `hsg`
  --    turns the sigma values into the permuted labels, on the identity side `labelFn` is
  --    `cellLabel`.
  -- 2. Case on the copy constraints, then on `permPoly = idPoly` (bad `β`); otherwise (★)
  --    (`RowIdentities.zero_or_eq`) is the last conjunct of the bad `γ` set.
  -- Step 1.
  have hcells : ∀ f : Fin m → ℕ → F,
      ∏ j : Fin m, ∏ r ∈ Finset.range u, f j r = ∏ c : Cell m u, f c.1 c.2 := by
    intro f
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun j _ => (Fin.prod_univ_eq_prod_range (f j) u).symm
  have hA : sideProd u v sg β γ =
      ∏ c : Cell m u, (v c.1 c.2 + β * cellLabel δ ω (τ c) + γ) := by
    unfold sideProd
    rw [hcells (fun j r => v j r + β * sg j r + γ)]
    exact Finset.prod_congr rfl fun c _ => by rw [hsg c]
  have hB : sideProd u v (labelFn δ ω) β γ =
      ∏ c : Cell m u, (v c.1 c.2 + β * cellLabel δ ω c + γ) := by
    unfold sideProd
    rw [hcells (fun j r => v j r + β * labelFn δ ω j r + γ)]
    rfl
  -- Step 2.
  by_cases hcs : CopySatisfied E (fun c : Cell m u => v c.1 c.2)
  · exact Or.inl hcs
  right
  by_cases hpe : permPoly (fun c : Cell m u => v c.1 c.2) (cellLabel δ ω) τ β =
      idPoly (fun c : Cell m u => v c.1 c.2) (cellLabel δ ω) β
  · exact Or.inl ⟨hcs, hpe⟩
  refine Or.inr ⟨hcs, hpe, ?_⟩
  rcases h.zero_or_eq hK with h0 | heq
  · exact Or.inl (hB ▸ h0)
  · exact Or.inr (hA ▸ hB ▸ heq)

section TwoVariable

variable {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]

omit [IsDomain K] in
/-- **From pairs to points of `Fin 2 → K`** (auxiliary, for `card_bad_pairs_le`; copied from the
    counting prototype `security-prototypes/counting-core/Permutation.lean`, which compiles with
    no `sorry`). The pairs `(β, γ) ∈ S × S'` where `P` vanishes are no more than the points of
    `Fintype.piFinset ![S, S']` where it vanishes, the form of Mathlib's Schwartz-Zippel.
    Proof: `(β, γ) ↦ ![β, γ]` is injective (`Finset.card_le_card_of_injOn`). -/
theorem card_filter_product_le_card_filter_piFinset (P : MvPolynomial (Fin 2) K)
    (S S' : Finset K) :
    ((S ×ˢ S').filter fun bg : K × K => MvPolynomial.eval ![bg.1, bg.2] P = 0).card
      ≤ ((Fintype.piFinset fun i : Fin 2 => (![S, S'] : Fin 2 → Finset K) i).filter
          fun x => MvPolynomial.eval x P = 0).card := by
  -- Strategy: map a pair to the vector `![β, γ]`; membership by `fin_cases` on the coordinate;
  -- injectivity by evaluating the two coordinates.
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

/-- **Schwartz-Zippel in two variables, both from one set `S`** (auxiliary, for
    `card_bad_pairs_le`; copied from the counting prototype, theorem
    `card_filter_eval₂_eq_zero_le_of_totalDegree_le`): a non-zero `P` of total degree at most
    `d` vanishes on at most `d * #S` of the pairs of `S × S`.
    Proof: `card_filter_product_le_card_filter_piFinset`, then
    `MvPolynomial.schwartz_zippel_totalDegree` (a bound on a fraction in `ℚ≥0`), cleared of its
    denominator `#S ^ 2`. -/
theorem card_filter_eval₂_eq_zero_le_of_totalDegree_le {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0)
    {d : ℕ} (hd : P.totalDegree ≤ d) (S : Finset K) :
    ((S ×ˢ S).filter fun bg : K × K => MvPolynomial.eval ![bg.1, bg.2] P = 0).card
      ≤ d * S.card := by
  -- Strategy: an empty `S` gives `0 ≤ 0`; otherwise the bridge, Schwartz-Zippel, and
  -- `div_le_iff₀` to multiply out `#S ^ 2`.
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

open Classical in
/-- **Joint count** over `S × S` (both challenges from one finite set): at most `(2N - 1)·|S|`
    pairs satisfy (★) when the table is not invariant.
    Hypotheses: `hv` the table is not invariant; `ι` injective (an embedding).
    Proof: `B · (B - A)` is non-zero (`PermutationFingerprint.polynomial_ne_zero`, `B` monic in
    `γ`) of total degree `≤ N + (N - 1)` (`totalDegree_polynomial_le`);
    `MvPolynomial.schwartz_zippel_totalDegree`, bridged as in the counting prototype
    (`card_filter_eval₂_eq_zero_le_of_totalDegree_le`). -/
theorem card_bad_pairs_le {v : U → F} {ι : U ↪ F} {τ : Equiv.Perm U} (hv : v ∘ τ ≠ v)
    (S : Finset F) :
    (Finset.filter (fun p : F × F => (∏ c, (v c + p.1 * ι c + p.2)) = 0 ∨
        (∏ c, (v c + p.1 * ι (τ c) + p.2)) = ∏ c, (v c + p.1 * ι c + p.2)) (S ×ˢ S)).card ≤
      (2 * Fintype.card U - 1) * S.card := by
  -- Strategy: as in the docstring.
  -- 1. `B = ∏ c, (v c + X₀ ι c + X₁)`, the identity side in the two variables `(β, γ)`, is not
  --    zero: each factor takes the value `1` at `(0, 1 - v c)`. Its total degree is at most `N`.
  -- 2. `D = PermutationFingerprint.polynomial v ι τ = B - (permuted side)` is not zero
  --    (`polynomial_ne_zero`, the table is not invariant) and of total degree at most `N - 1`
  --    (`totalDegree_polynomial_le`). `N ≥ 1`, since a table on no cell is invariant.
  -- 3. Every pair in the filter is a root of `B * D` (either factor vanishes), of total degree at
  --    most `2 N - 1`; `card_filter_eval₂_eq_zero_le_of_totalDegree_le` counts those roots.
  classical
  -- Step 1.
  set B : MvPolynomial (Fin 2) F := ∏ c, (MvPolynomial.C (v c) +
    MvPolynomial.X 0 * MvPolynomial.C (ι c) + MvPolynomial.X 1) with hBdef
  have hB0 : B ≠ 0 := by
    rw [hBdef]
    refine Finset.prod_ne_zero_iff.2 fun c _ h0 => ?_
    have h1 := congrArg (MvPolynomial.eval ![0, 1 - v c]) h0
    simp at h1
  have hfac : ∀ c, (MvPolynomial.C (v c) + MvPolynomial.X 0 * MvPolynomial.C (ι c) +
      MvPolynomial.X 1 : MvPolynomial (Fin 2) F).totalDegree ≤ 1 := by
    intro c
    refine (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · simp
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · simp
  have hBdeg : B.totalDegree ≤ Fintype.card U := by
    rw [hBdef]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun c _ => hfac c).trans ?_)
    simp
  -- Step 2.
  have hD0 := PermutationFingerprint.polynomial_ne_zero v ι τ hv
  have hDdeg := PermutationFingerprint.totalDegree_polynomial_le v ι τ
  have hN : 0 < Fintype.card U := by
    rcases isEmpty_or_nonempty U with hU | hU
    · exact absurd (_root_.funext fun c => isEmptyElim c) hv
    · exact Fintype.card_pos
  -- Step 3.
  have hP0 : B * PermutationFingerprint.polynomial v ι τ ≠ 0 := mul_ne_zero hB0 hD0
  have hPdeg : (B * PermutationFingerprint.polynomial v ι τ).totalDegree ≤
      2 * Fintype.card U - 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  refine le_trans (Finset.card_le_card ?_)
    (card_filter_eval₂_eq_zero_le_of_totalDegree_le hP0 hPdeg S)
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, ?_⟩
  have hBe : MvPolynomial.eval ![p.1, p.2] B = ∏ c, (v c + p.1 * ι c + p.2) := by
    simp [hBdef]
  have hDe : MvPolynomial.eval ![p.1, p.2] (PermutationFingerprint.polynomial v ι τ) =
      (∏ c, (v c + p.1 * ι c + p.2)) - ∏ c, (v c + p.1 * ι (τ c) + p.2) := by
    simp [PermutationFingerprint.fingerprint]
  rw [map_mul, mul_eq_zero, hBe, hDe, sub_eq_zero]
  rcases hp.2 with h0 | heq
  · exact Or.inl h0
  · exact Or.inr heq.symm

/-- **The part of `KeyOf` the permutation argument uses** (local stand-in for Core's
    `PermutationOk`): labels separate cells, sigma values are permuted labels, `τ` joins `E`. -/
structure PermutationOk {m u : ℕ} (n : ℕ) (ω δ : F) (τ : Equiv.Perm (Cell m u))
    (E : List (Cell m u × Cell m u)) (sg : Fin m → ℕ → F) : Prop where
  /-- Distinct labels (`δ ≠ 0`, disjoint cosets, `ω` of order `n`). -/
  labels : LabelsOk n m u ω δ
  /-- The sigma polynomials carry the permuted labels on the usable cells. -/
  sigma : ∀ c : Cell m u, sg c.1 c.2 = cellLabel δ ω (τ c)
  /-- The key's permutation joins every copy constraint. -/
  joins : Joins τ E

/-- `PermutationOk` can hold (no column, one row of the domain). -/
example : PermutationOk (F := F) (m := 0) (u := 0) 1 1 1 1 [] (fun _ _ => 0) :=
  ⟨⟨IsPrimitiveRoot.one, Nat.zero_le _, one_ne_zero, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩,
    fun c => c.1.elim0, fun _ he => by simp at he⟩

section RealCells

/-- `5` is prime, so that `ZMod 5` is a field in the examples with real cells. -/
local instance fact_prime_five_count : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- **`PermutationOk` with real cells and a non-trivial permutation** (layer I's non-vacuity,
    SPEC §8 V1): over `ZMod 5`, the two columns and two rows of `labelsOk_zmod5`
    (`n = 2`, `ω = 4`, `δ = 2`), the key's permutation the swap of cells `(0, 0)` and `(1, 1)`,
    one copy constraint between them, and the sigma values the permuted labels.
    Proof: `labelsOk_zmod5`; the sigma field by unfolding the `if` on the usable rows; the swap
    sends `(0, 0)` to `(1, 1)` in one step (`SameCycle` with exponent `1`). -/
example : PermutationOk (F := ZMod 5) (m := 2) (u := 2) 2 4 2
    (Equiv.swap ((0, 0) : Cell 2 2) (1, 1)) [((0, 0), (1, 1))]
    (fun j r => if h : r < 2 then
      cellLabel (2 : ZMod 5) 4 (Equiv.swap ((0, 0) : Cell 2 2) (1, 1) (j, ⟨r, h⟩)) else 0) := by
  refine ⟨labelsOk_zmod5, ?_, ?_⟩
  · rintro ⟨j, r⟩
    simp only [r.2, ↓reduceDIte]
  · intro e he
    rw [List.mem_singleton] at he
    subst he
    exact ⟨1, by simp⟩

/-- **The copy constraint of that example is real**: the table that puts `1` on cell `(0, 0)` and
    `0` elsewhere does not satisfy it, so `CopySatisfied` is not trivially true there. -/
example : ¬ CopySatisfied [(((0, 0) : Cell 2 2), ((1, 1) : Cell 2 2))]
    (fun c : Cell 2 2 => if c = (0, 0) then (1 : ZMod 5) else 0) := by
  intro h
  have h1 := h _ (List.mem_singleton_self _)
  simp at h1

end RealCells

end Midfall.Security.Permutation
