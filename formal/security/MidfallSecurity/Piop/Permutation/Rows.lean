import MidfallSecurity.Piop.Permutation.Cells

/-!
# The identities of the permutation argument on the rows (crude skeleton)

What this file is: (H1)-(H4) of R/02 §1.1 as a predicate on field values, Step 1 of the proof
(telescoping to `e · A = B`, `e ∈ {0,1}`), and the completeness facts (R/02 §5.3, §5.7).
What it is for: `Count.lean` turns (★) into counts. Where it sits: imports `Cells.lean`.
Main declarations: `chunk`, `RowIdentities`, `sideProd`, `RowIdentities.telescope`,
`RowIdentities.zero_or_eq`, `rowIdentities_of_zero_first_row`, `exists_rowIdentities`; the
auxiliary `telescope_of_steps` (telescoping without the end rule) and `sideProd_eq_prod_cells`.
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
  -- Strategy: induction on `i` (the bound `hi` is reverted with it). Step: split off the last
  -- factor (`prod_range_succ`), use `hstep i` to trade `z (i + 1) * Q i` for `z i * N i`, then the
  -- induction hypothesis; the rest is commutativity (`mul_right_comm`, `mul_assoc`).
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < n := hi
    rw [prod_range_succ, prod_range_succ, ← mul_assoc (z 0), ← ih hi'.le,
      mul_comm (∏ j ∈ Finset.range i, Q j) (Q i), ← mul_assoc, hstep i hi', mul_right_comm]

/-- **Telescoping from the three identities it uses** (auxiliary: the proof of
    `RowIdentities.telescope`, with the start, link and step rules as separate hypotheses and
    without the end rule `last`, so that `exists_rowIdentities` can use it before it knows the
    end value).
    Hypotheses: `hK`, `hK0` as in `RowIdentities.telescope`; `hstart`, `hlink`, `hstep` the
    fields `start`, `link`, `step` of `RowIdentities`.
    Does not say: that the end value is `0` or `1`.
    Proof: as `RowIdentities.telescope` says. -/
theorem telescope_of_steps {ℓ m u K : ℕ} {v sg lab : Fin m → ℕ → F} {β γ : F}
    {Z : ℕ → ℕ → F} (hK : m ≤ K * ℓ) (hK0 : 0 < K) (hstart : Z 0 0 = 1)
    (hlink : ∀ a, 0 < a → a < K → Z a 0 = Z (a - 1) u)
    (hstep : ∀ a, a < K → ∀ r, r < u →
      Z a (r + 1) * ∏ j ∈ chunk ℓ m a, (v j r + β * sg j r + γ) =
        Z a r * ∏ j ∈ chunk ℓ m a, (v j r + β * lab j r + γ)) :
    Z (K - 1) u * sideProd u v sg β γ = sideProd u v lab β γ := by
  -- Strategy (R/02 §4 Claims 1a, 1b).
  -- 1. (`hset`) Per set `a < K`, `prefix_invariant'` on the rows `r < u` with the step rule:
  --    `Z a u * ∏ r, Q a r = Z a 0 * ∏ r, N a r`, `Q` the permuted side, `N` the identity side of
  --    set `a` at row `r`.
  -- 2. (`hchain`) Induction on `a`: `Z a u * ∏ a' ≤ a, ∏ r, Q a' r = ∏ a' ≤ a, ∏ r, N a' r`; the
  --    base uses `start` (`Z 0 0 = 1`), the step `link` (`Z (a + 1) 0 = Z a u`).
  -- 3. (`hregroup`) The product over sets, rows and the columns of each set is the product over
  --    all cells: swap sets and rows (`prod_comm`), then the sets are the fibres of
  --    `j ↦ j / ℓ` (`prod_fiberwise_of_maps_to`; every `j < m ≤ K ℓ` has `j / ℓ < K`,
  --    `Nat.div_lt_of_lt_mul`), then swap back.
  -- 4. Step 2 at `a = K - 1`, rewritten by step 3 on both sides.
  -- Step 1.
  have hset : ∀ a < K, Z a u * ∏ r ∈ range u, ∏ j ∈ chunk ℓ m a, (v j r + β * sg j r + γ) =
      Z a 0 * ∏ r ∈ range u, ∏ j ∈ chunk ℓ m a, (v j r + β * lab j r + γ) := fun a ha =>
    prefix_invariant' (fun r => ∏ j ∈ chunk ℓ m a, (v j r + β * lab j r + γ))
      (fun r => ∏ j ∈ chunk ℓ m a, (v j r + β * sg j r + γ)) (Z a) u
      (fun r hr => hstep a ha r hr) le_rfl
  -- Step 2.
  have hchain : ∀ a < K,
      Z a u * ∏ a' ∈ range (a + 1), ∏ r ∈ range u, ∏ j ∈ chunk ℓ m a', (v j r + β * sg j r + γ) =
        ∏ a' ∈ range (a + 1), ∏ r ∈ range u, ∏ j ∈ chunk ℓ m a', (v j r + β * lab j r + γ) := by
    intro a
    induction a with
    | zero =>
      intro h0
      rw [zero_add, prod_range_one, prod_range_one, hset 0 h0, hstart, one_mul]
    | succ a ih =>
      intro ha
      have e1 := hset (a + 1) ha
      have e2 := hlink (a + 1) (Nat.succ_pos a) ha
      rw [Nat.add_sub_cancel] at e2
      rw [e2] at e1
      rw [prod_range_succ _ (a + 1), prod_range_succ _ (a + 1), ← ih (by omega)]
      linear_combination
        (∏ a' ∈ range (a + 1), ∏ r ∈ range u, ∏ j ∈ chunk ℓ m a', (v j r + β * sg j r + γ)) * e1
  -- Step 3.
  have hmaps : ∀ j ∈ (univ : Finset (Fin m)), (j : ℕ) / ℓ ∈ range K := by
    intro j _
    rw [mem_range]
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le j.2 (hK.trans (le_of_eq (mul_comm K ℓ))))
  have hregroup : ∀ s : Fin m → ℕ → F,
      ∏ a ∈ range K, ∏ r ∈ range u, ∏ j ∈ chunk ℓ m a, (v j r + β * s j r + γ) =
        sideProd u v s β γ := by
    intro s
    unfold sideProd
    rw [prod_comm]
    conv_rhs => rw [prod_comm]
    exact prod_congr rfl fun r _ =>
      prod_fiberwise_of_maps_to hmaps (fun j => v j r + β * s j r + γ)
  -- Step 4.
  have hfin := hchain (K - 1) (Nat.sub_lt hK0 one_pos)
  have hK1 : K - 1 + 1 = K := by omega
  rw [hK1, hregroup sg, hregroup lab] at hfin
  exact hfin

/-- **Step 1: the end value times the permuted product is the identity product.**
    Hypotheses: `hK` the sets cover the columns; `hK0` at least one set.
    Proof: `prefix_invariant'` per set, `start` and `link` to chain the sets, then regroup the
    cells by `Finset.prod_fiberwise_of_maps_to` (`Nat.div_lt_of_lt_mul`) and `Finset.prod_comm`. -/
theorem RowIdentities.telescope {ℓ m u K : ℕ} {v sg lab : Fin m → ℕ → F} {β γ : F}
    {Z : ℕ → ℕ → F} (hK : m ≤ K * ℓ) (hK0 : 0 < K)
    (h : RowIdentities ℓ m u K v sg lab β γ Z) :
    Z (K - 1) u * sideProd u v sg β γ = sideProd u v lab β γ := by
  -- Strategy (R/02 §4 Claims 1a, 1b): `telescope_of_steps`, whose proof is the argument:
  -- per set `prefix_invariant'`, chain the sets with `start` and `link`, regroup the cells by
  -- set (`Finset.prod_fiberwise_of_maps_to`, `Nat.div_lt_of_lt_mul`) and `Finset.prod_comm`.
  exact telescope_of_steps hK hK0 (h.start hK0) h.link h.step

/-- **(★): the identity product is zero, or the two products are equal.**
    Proof: `K = 0` forces `m = 0` (both products are 1); else `e * e = e` gives `e ∈ {0,1}`;
    rewrite `telescope`. -/
theorem RowIdentities.zero_or_eq {ℓ m u K : ℕ} {v sg lab : Fin m → ℕ → F} {β γ : F}
    {Z : ℕ → ℕ → F} (hK : m ≤ K * ℓ) (h : RowIdentities ℓ m u K v sg lab β γ Z) :
    sideProd u v lab β γ = 0 ∨ sideProd u v sg β γ = sideProd u v lab β γ := by
  -- Strategy: if `K = 0`, `hK` forces `m = 0` and both products are empty (right disjunct).
  -- Otherwise the end value `e = Z (K - 1) u` has `e * e = e` (`last`), so `e * (e - 1) = 0`
  -- and `e = 0` or `e = 1` (`mul_eq_zero`); `telescope` reads `e * A = B`, which gives `B = 0`
  -- or `A = B`.
  rcases Nat.eq_zero_or_pos K with hK0 | hK0
  · subst hK0
    have hm : m = 0 := by simpa using hK
    subst hm
    right
    simp [sideProd]
  · have ht := h.telescope hK hK0
    have hl := h.last hK0
    have he : Z (K - 1) u * (Z (K - 1) u - 1) = 0 := by rw [mul_sub, mul_one, hl, sub_self]
    rcases mul_eq_zero.1 he with h0 | h1
    · rw [h0, zero_mul] at ht
      exact Or.inl ht.symm
    · rw [sub_eq_zero.1 h1, one_mul] at ht
      exact Or.inr ht

/-- **The zero end is real**: if an identity-side factor of row 0 of set 0 vanishes, the products
    `1` at `(0,0)` and `0` elsewhere satisfy every identity, whatever the table.
    Proof: each field by `simp`; the step at `(0,0)` by `Finset.prod_eq_zero hj h0`. -/
theorem rowIdentities_of_zero_first_row {ℓ m u K : ℕ} {v sg lab : Fin m → ℕ → F} {β γ : F}
    (hu : 0 < u) (j₀ : Fin m) (hj : j₀ ∈ chunk ℓ m 0) (h0 : v j₀ 0 + β * lab j₀ 0 + γ = 0) :
    RowIdentities ℓ m u K v sg lab β γ (fun a t => if a = 0 ∧ t = 0 then 1 else 0) := by
  -- Strategy: as in the docstring. `start` reads the `1`; `last` and `link` read only zeros
  -- (row `u ≠ 0`, set `a ≠ 0`); in `step` the left side is zero (row `r + 1 ≠ 0`), and the right
  -- side is zero too: either its product value is `0`, or `(a, r) = (0, 0)` and the product over
  -- set `0` has the zero factor of `j₀`.
  refine ⟨fun _ => by simp, fun _ => by simp [hu.ne'], fun a ha _ => by simp [ha.ne', hu.ne'],
    ?_⟩
  intro a _ r _
  simp only [Nat.add_one_ne_zero, and_false, ↓reduceIte, zero_mul]
  split_ifs with h00
  · obtain ⟨rfl, rfl⟩ := h00
    rw [Finset.prod_eq_zero hj h0, mul_zero]
  · rw [zero_mul]

/-- **`sideProd` as a product over the cells** (auxiliary, for `exists_rowIdentities`): the
    product over the columns `j < m` and the usable rows `r < u` is the product over
    `Cell m u = Fin m × Fin u`.
    Proof: `Fintype.prod_prod_type`, `Fin.prod_univ_eq_prod_range`. -/
theorem sideProd_eq_prod_cells {m : ℕ} (u : ℕ) (v s : Fin m → ℕ → F) (β γ : F) :
    sideProd u v s β γ = ∏ c : Cell m u, (v c.1 c.2 + β * s c.1 c.2 + γ) := by
  -- Regroup the cells by column, then read the rows of a column as `range u`.
  unfold sideProd
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun j _ =>
    (Fin.prod_univ_eq_prod_range (fun r => v j r + β * s j r + γ) u).symm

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
  -- 1. `R a t = ∏ r < t, N a r / Q a r` (`N`, `Q` the identity and permuted factors of set `a` at
  --    row `r`; `Q a r ≠ 0` on the usable rows by `hgood`) and
  --    `Z a t = (∏ a' < a, R a' u) * R a t`: the running product of each set, started from the end
  --    value of the previous set.
  -- 2. `start` and `link` by `prod_range_succ`; `step` by `div_mul_cancel₀`.
  -- 3. The end value: `telescope_of_steps` (which does not need `last`) gives `e * A = B`; `A = B`
  --    by invariance (`hsg`, `hv`, `Equiv.prod_comp` over the cells, `sideProd_eq_prod_cells`) and
  --    `A ≠ 0` (`hgood`), so `e = 1`, which also gives the field `last`.
  classical
  -- Step 1.
  have hQ : ∀ a, ∀ r < u, ∏ j ∈ chunk ℓ m a, (v j r + β * sg j r + γ) ≠ 0 := fun a r hr =>
    Finset.prod_ne_zero_iff.2 fun j _ => hgood j r hr
  let R : ℕ → ℕ → F := fun a t => ∏ r ∈ range t,
    ((∏ j ∈ chunk ℓ m a, (v j r + β * labelFn δ ω j r + γ)) /
      ∏ j ∈ chunk ℓ m a, (v j r + β * sg j r + γ))
  let Z : ℕ → ℕ → F := fun a t => (∏ a' ∈ range a, R a' u) * R a t
  -- Step 2.
  have hstart : Z 0 0 = 1 := by simp [Z, R]
  have hlink : ∀ a, 0 < a → a < K → Z a 0 = Z (a - 1) u := by
    intro a ha _
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    simp only [Z, R, range_zero, prod_empty, mul_one, Nat.add_sub_cancel, prod_range_succ]
  have hstep : ∀ a, a < K → ∀ r, r < u →
      Z a (r + 1) * ∏ j ∈ chunk ℓ m a, (v j r + β * sg j r + γ) =
        Z a r * ∏ j ∈ chunk ℓ m a, (v j r + β * labelFn δ ω j r + γ) := by
    intro a _ r hr
    simp only [Z, R, prod_range_succ]
    rw [mul_assoc, mul_assoc, div_mul_cancel₀ _ (hQ a r hr), ← mul_assoc]
  -- Step 3.
  have hA0 : sideProd u v sg β γ ≠ 0 := by
    unfold sideProd
    exact Finset.prod_ne_zero_iff.2 fun j _ =>
      Finset.prod_ne_zero_iff.2 fun r hr => hgood j r (Finset.mem_range.1 hr)
  have hAB : sideProd u v sg β γ = sideProd u v (labelFn δ ω) β γ := by
    rw [sideProd_eq_prod_cells, sideProd_eq_prod_cells]
    calc ∏ c : Cell m u, (v c.1 c.2 + β * sg c.1 c.2 + γ)
        = ∏ c : Cell m u, (v (τ c).1 (τ c).2 + β * cellLabel δ ω (τ c) + γ) :=
          Finset.prod_congr rfl fun c _ => by
            rw [hsg c, show v (τ c).1 (τ c).2 = v c.1 c.2 from congrFun hv c]
      _ = ∏ c : Cell m u, (v c.1 c.2 + β * labelFn δ ω c.1 c.2 + γ) :=
          Equiv.prod_comp τ (fun c : Cell m u => v c.1 c.2 + β * cellLabel δ ω c + γ)
  have hend : 0 < K → Z (K - 1) u = 1 := by
    intro hK0
    have he := telescope_of_steps hK hK0 hstart hlink hstep
    rw [← hAB] at he
    exact mul_right_cancel₀ hA0 (he.trans (one_mul _).symm)
  exact ⟨Z, ⟨fun _ => hstart, fun hK0 => by rw [hend hK0, one_mul], hlink, hstep⟩, hend⟩

end Midfall.Security.Permutation
