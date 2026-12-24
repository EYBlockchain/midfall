import MidfallSecurity.Piop.Permutation.Cells

/-!
# The identities of the permutation argument on the rows (crude skeleton)

What this file is: (H1)-(H4) of R/02 §1.1 as a predicate on field values, Step 1 of the proof
(telescoping to `e · A = B`, `e ∈ {0,1}`), and the completeness facts (R/02 §5.3, §5.7).
What it is for: `Count.lean` turns (★) into counts. Where it sits: imports `Cells.lean`.
Main declarations: `chunk`, `RowIdentities`, `sideProd`, `RowIdentities.telescope`,
`RowIdentities.zero_or_eq`, `rowIdentities_of_zero_first_row`, `exists_rowIdentities`.
How to read it: `v j r` is column `j` at row `ω^r`, `sg` the sigma values, `lab` the labels,
`Z a t` product `a` at row `t ≤ u`. What it does not do: no polynomial, no challenge count.
-/

set_option autoImplicit false

namespace Midfall.Security.Permutation

open Finset

variable {F : Type} [Field F]

/-- The columns of set `a`: positions `j` with `j / ℓ = a` (`Vec::chunks(ℓ)`, `chunkOf`). -/
def chunk (ℓ m a : ℕ) : Finset (Fin m) := Finset.univ.filter fun j => (j : ℕ) / ℓ = a

/-- **The identities on the rows** ((H1)-(H4) of R/02 §1.1): start, end in `{0,1}`, links,
    product rule on the usable rows `r < u`. -/
structure RowIdentities (ℓ m u K : ℕ) (v sg lab : Fin m → ℕ → F) (β γ : F) (Z : ℕ → ℕ → F) :
    Prop where
  /-- `l_0 · (1 - z_0)`. -/
  start : 0 < K → Z 0 0 = 1
  /-- `l_last · (z² - z)` on the last product. -/
  last : 0 < K → Z (K - 1) u * Z (K - 1) u = Z (K - 1) u
  /-- `l_0 · (z_a - z_{a-1}(ω^u ·))`. -/
  link : ∀ a, 0 < a → a < K → Z a 0 = Z (a - 1) u
  /-- The product rule, `(1 - (l_last + l_blind))`-gated. -/
  step : ∀ a, a < K → ∀ r, r < u →
    Z a (r + 1) * ∏ j ∈ chunk ℓ m a, (v j r + β * sg j r + γ) =
      Z a r * ∏ j ∈ chunk ℓ m a, (v j r + β * lab j r + γ)

/-- The product over all cells of `v + β · s + γ`. -/
def sideProd {m : ℕ} (u : ℕ) (v s : Fin m → ℕ → F) (β γ : F) : F :=
  ∏ j : Fin m, ∏ r ∈ range u, (v j r + β * s j r + γ)

/-- ArkLib's `CyclicProduct.prefix_invariant` with any start value. No division.
    Proof: induction on `i` with `Finset.prod_range_succ`. -/
theorem prefix_invariant' {R : Type*} [CommMonoid R] (N Q z : ℕ → R) (n : ℕ)
    (hstep : ∀ i < n, z (i + 1) * Q i = z i * N i) {i : ℕ} (hi : i ≤ n) :
    z i * ∏ j ∈ Finset.range i, Q j = z 0 * ∏ j ∈ Finset.range i, N j := by
  -- Strategy: `Nat.le_induction`; `prod_range_succ`, `hstep`, `ac_rfl`.
  sorry

/-- **Step 1: the end value times the permuted product is the identity product.**
    Hypotheses: `hK` the sets cover the columns; `hK0` at least one set.
    Proof: `prefix_invariant'` per set, `start` and `link` to chain the sets, then regroup the
    cells by `Finset.prod_fiberwise_of_maps_to` (`Nat.div_lt_of_lt_mul`) and `Finset.prod_comm`. -/
theorem RowIdentities.telescope {ℓ m u K : ℕ} {v sg lab : Fin m → ℕ → F} {β γ : F}
    {Z : ℕ → ℕ → F} (hK : m ≤ K * ℓ) (hK0 : 0 < K)
    (h : RowIdentities ℓ m u K v sg lab β γ Z) :
    Z (K - 1) u * sideProd u v sg β γ = sideProd u v lab β γ := by
  -- Strategy: as in the docstring (R/02 §4 Claims 1a, 1b).
  sorry

/-- **(★): the identity product is zero, or the two products are equal.**
    Proof: `K = 0` forces `m = 0` (both products are 1); else `e * e = e` gives `e ∈ {0,1}`;
    rewrite `telescope`. -/
theorem RowIdentities.zero_or_eq {ℓ m u K : ℕ} {v sg lab : Fin m → ℕ → F} {β γ : F}
    {Z : ℕ → ℕ → F} (hK : m ≤ K * ℓ) (h : RowIdentities ℓ m u K v sg lab β γ Z) :
    sideProd u v lab β γ = 0 ∨ sideProd u v sg β γ = sideProd u v lab β γ := by
  -- Strategy: `mul_self_eq_self` style case split, `telescope`.
  sorry

/-- **The zero end is real**: if an identity-side factor of row 0 of set 0 vanishes, the products
    `1` at `(0,0)` and `0` elsewhere satisfy every identity, whatever the table.
    Proof: each field by `simp`; the step at `(0,0)` by `Finset.prod_eq_zero hj h0`. -/
theorem rowIdentities_of_zero_first_row {ℓ m u K : ℕ} {v sg lab : Fin m → ℕ → F} {β γ : F}
    (hu : 0 < u) (j₀ : Fin m) (hj : j₀ ∈ chunk ℓ m 0) (h0 : v j₀ 0 + β * lab j₀ 0 + γ = 0) :
    RowIdentities ℓ m u K v sg lab β γ (fun a t => if a = 0 ∧ t = 0 then 1 else 0) := by
  -- Strategy: as in the docstring.
  sorry

/-- **Completeness on the rows**: an invariant table with no zero permuted-side factor has
    products that satisfy every identity and end at 1.
    Hypotheses: `hv` invariance; `hgood` no zero denominator (cannot be dropped, R/02 §4 C3).
    Proof: `Z` by the recursion `Z a (t+1) = Z a t * N / Q`, `Z (a+1) 0 = Z a u`
    (`CyclicProduct.ratioPrefix`); the end value is `B / A = 1` (`Equiv.prod_comp`). -/
theorem exists_rowIdentities {ℓ m u K : ℕ} {v : Fin m → ℕ → F} {β γ : F} {δ ω : F}
    (τ : Equiv.Perm (Cell m u)) (sg : Fin m → ℕ → F)
    (hsg : ∀ c : Cell m u, sg c.1 c.2 = cellLabel δ ω (τ c)) (hK : m ≤ K * ℓ)
    (hv : (fun c : Cell m u => v c.1 c.2) ∘ τ = fun c => v c.1 c.2)
    (hgood : ∀ j : Fin m, ∀ r < u, v j r + β * sg j r + γ ≠ 0) :
    ∃ Z : ℕ → ℕ → F, RowIdentities ℓ m u K v sg (labelFn δ ω) β γ Z ∧
      (0 < K → Z (K - 1) u = 1) := by
  -- Strategy: as in the docstring; `div_mul_cancel₀` for each step.
  sorry

end Midfall.Security.Permutation
