import MidfallSecurity.Piop.Permutation.Rows

/-!
# The bad challenges of the permutation argument, and its soundness on the rows (crude skeleton)

What this file is: Step 2 of R/02 §4 as counts (decision S3), in two stages, one per challenge
of the hash chain (`β`, then `γ` for a good `β`), and as a joint count over `S × S`.
What it is for: the `β` and `γ` rows of SPEC §6.3 and the permutation disjunct of T3.
Where it sits: imports `Rows.lean` (and `Local.lean` for `AtMost`); used by `Polys.lean`.
Main declarations: `idPoly`, `permPoly`, `badBeta`, `badGamma`, `atMost_badBeta`,
`atMost_badGamma`, `perm_sound_rows`, `card_bad_pairs_le`, `PermutationOk`.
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
  -- Strategy: as in the docstring; `copySatisfied_of_invariant` for `v ∘ τ ≠ v`.
  sorry

/-- **At most `2N - 1` bad `γ`** for each `β`.
    Hypotheses: none beyond the definition (the good `β` is a conjunct of the set).
    Does not say: `2N - 2`, which holds (the `γ^(N-1)` coefficients agree) but is not stated.
    Proof: `idPoly` is monic of degree `N` (`monic_prod_of_monic`), `N` roots (`card_roots'`);
    `permPoly - idPoly` is non-zero of degree `< N` (`degree_sub_lt`), `N - 1` roots; union. -/
theorem atMost_badGamma (E : List (U × U)) (v ι : U → F) (τ : Equiv.Perm U) (β : F) :
    AtMost (badGamma E v ι τ β) (2 * Fintype.card U - 1) := by
  -- Strategy: as in the docstring; `eval_prod` links the polynomial to the products.
  sorry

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
  sorry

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
  sorry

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

end Midfall.Security.Permutation
