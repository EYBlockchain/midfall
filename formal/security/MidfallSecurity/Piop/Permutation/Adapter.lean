import MidfallSecurity.Core.Key
import MidfallSecurity.Piop.Permutation.Polys
import Midfall.Spec.Assumptions.TwoAdicity

/-!
# Core → layer C adapter, `frDelta_labelsOk`, and polynomials from row values (S5a)

## What this file is

The glue between Core's permutation predicate (`Midfall.Security.PermutationOk C`, on the circuit's
`σ : ℕ × ℕ → ℕ × ℕ`) and the hypotheses of layer C's soundness theorem `perm_sound_polys`
(`Piop/Permutation/Polys.lean`), together with two lemmas the completeness direction needs:
`frDelta_labelsOk` (Rust's `DELTA` separates the cosets of every power-of-two domain with fewer
than `254760293` columns, research/02 §5.1) and `exists_polys_of_rows` (row values are the values
of polynomials of degree `< n`, research/02 §5.7).

## What it is for

S5a of `docs/security/F-assembly.md` (§3.3): the assembly turns a `PermutationOk C` into the
cell permutation, the labelling predicate and the sigma values that layer C's `perm_sound_polys`
requires.

## Where it sits

Imports `Core/Key.lean`, `Piop/Permutation/Polys.lean` and `Spec/Assumptions/TwoAdicity.lean`
(for `frDelta`, its two-adicity facts and `r_sub_one_eq`). Nothing imports it yet; the assembly
(S5/S6) is to import it.

## The main declarations

* `sigmaPermOfBij`, `sigmaPerm`: the `Equiv.Perm` on the usable cells `Cell m u` induced by
  `σ` from its bijection of `C.permCells` (`Set.BijOn`); `sigmaPermOfBij_apply_val`,
  `cellLabel_sigmaPerm`.
* `labelsOk_of_bij`, `labelsOk_of_perm`, `labelsOk_of_keyOf`: Core's permutation conditions
  (with a primitive root from `KeyOf.domain`) give layer C's `LabelsOk`.
* `eval_sigmaPoly`, `sigmaPoly_eval_eq_cellLabel`: Core's sigma polynomials interpolate the
  permuted labels on the domain, the `hsg` hypothesis of `perm_sound_polys`.
* `frDelta_labelsOk`: `frDelta` requires no coset separation for any `2^k` domain and fewer than
  `254760293` permutation columns (`LabelsOk (2^k) m u ω frDelta`).
* `exists_polys_of_rows`: given the row values `Z a t` on the usable rows there are polynomials
  `z a` of degree `< n` with `(z a).eval (ω ^ t) = Z a t` for `t ≤ u`; the degree is in the
  polynomial `degree` (with `⊥` for `0`), as in research/02 §5.7.
* `exists_permPolys_of_rows`, `natDegree_lt_of_degree_lt`: corollaries for a whole `PermPolys`
  and in the `natDegree` form.

## How to read it

`Cell m u` is `Fin m × Fin u` (`Piop/Permutation/Cells.lean`), with `m` the number of permutation
columns and `u = C.usable = C.n - (C.blinding + 1)` the number of usable rows. Core's `permCells`
is the set of raw pairs `(j, r)` with `j < m` and `r < u`; `sigmaPerm` is `C.σ` transported to
`Cell m u`. `C.n = 2 ^ C.k` definitionally, so `DomainOk.primitive` is `IsPrimitiveRoot C.ω C.n`.

## What it does not do

No `Joins τ E`: Core has no copy-constraint list `E` (its relation constrains every cell directly
in `Circuit.Satisfied.copies`); the assembly chooses `E` and proves `Joins` there. No proof that
the key's commitments are the sigma polynomials (that is `KeyOf.sigma`). No `PermutationOk` of
layer C on a list `E`.
-/

set_option autoImplicit false

open Polynomial Midfall.Halo2

namespace Midfall.Security.Permutation

variable {F : Type} [Field F] {p : ℕ} [Fact (Nat.Prime p)]

/-- **The number of usable rows is at most the number of rows.** -/
theorem usable_le_n {F : Type} (C : Circuit F) : C.usable ≤ C.n :=
  Nat.sub_le _ _

/-- **A cell of `Cell m u` is a pair in `C.permCells`.**  Auxiliary for the cell bijection. -/
theorem mem_permCells_of_cell {F : Type} [Field F] (C : Circuit F)
    (c : Cell C.cs.permutation.columns.size C.usable) :
    ((c.1 : ℕ), (c.2 : ℕ)) ∈ C.permCells := by
  -- Both components are below their `Fin` bounds.
  simp [Circuit.permCells, c.1.isLt, c.2.isLt]

/-- The action of `C.σ` transported to `Cell m u`, before packaging it as an equivalence. -/
noncomputable def sigmaFunOfBij {F : Type} [Field F] (C : Circuit F)
    (h : Set.BijOn C.σ C.permCells C.permCells)
    (c : Cell C.cs.permutation.columns.size C.usable) :
    Cell C.cs.permutation.columns.size C.usable :=
  let p := C.σ ((c.1 : ℕ), (c.2 : ℕ))
  have hp : p ∈ C.permCells := h.1 (mem_permCells_of_cell C c)
  (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)

/-- **On raw pairs, `sigmaFunOfBij` is `C.σ`.** -/
theorem sigmaFunOfBij_val {F : Type} [Field F] (C : Circuit F)
    (h : Set.BijOn C.σ C.permCells C.permCells)
    (c : Cell C.cs.permutation.columns.size C.usable) :
    (((sigmaFunOfBij C h c).1 : ℕ), ((sigmaFunOfBij C h c).2 : ℕ)) =
      C.σ ((c.1 : ℕ), (c.2 : ℕ)) :=
  rfl

/-- **The cell permutation induced by a bijection `σ` of `C.permCells`.**

    * In words: `C.σ` maps usable cells to usable cells bijectively; transport it from the raw
      pair type `ℕ × ℕ` to `Cell m u = Fin m × Fin u`, with `m` the number of permutation columns
      and `u = C.usable`.
    * Hypotheses: `h`, `C.σ` is a bijection of `C.permCells` onto itself (`PermutationOk.bij`).
    * Does not say: what `σ` does outside `permCells` (there it is ignored).
    * Proof: `Equiv.ofBijective` on `sigmaFunOfBij`; injectivity and surjectivity are those of
      `h`, read through `Fin` and `Prod` extensionality. -/
noncomputable def sigmaPermOfBij (C : Circuit F)
    (h : Set.BijOn C.σ C.permCells C.permCells) :
    Equiv.Perm (Cell C.cs.permutation.columns.size C.usable) :=
  Equiv.ofBijective (sigmaFunOfBij C h)
    ⟨fun c c' heq => by
        -- Injectivity of `σ` on `permCells`, then componentwise `Fin` equality.
        change sigmaFunOfBij C h c = sigmaFunOfBij C h c' at heq
        have hmem := mem_permCells_of_cell C c
        have hmem' := mem_permCells_of_cell C c'
        have hp : (C.σ ((c.1 : ℕ), (c.2 : ℕ))) =
            (C.σ ((c'.1 : ℕ), (c'.2 : ℕ))) := by
          have h1 := congrArg (fun x : Cell _ _ => ((x.1 : ℕ), (x.2 : ℕ))) heq
          simpa only [sigmaFunOfBij_val] using h1
        have hpair := h.2.1 hmem hmem' hp
        have h1 : (c.1 : ℕ) = (c'.1 : ℕ) := congrArg Prod.fst hpair
        have h2 : (c.2 : ℕ) = (c'.2 : ℕ) := congrArg Prod.snd hpair
        exact Prod.ext (Fin.ext h1) (Fin.ext h2),
      fun c' => by
        -- Surjectivity of `σ` on `permCells`: take a preimage pair and read it as a cell.
        have hmem' := mem_permCells_of_cell C c'
        obtain ⟨p, hp, hpσ⟩ := h.2.2 hmem'
        have hp' : p.1 < C.cs.permutation.columns.size ∧ p.2 < C.usable := by
          simpa [Circuit.permCells] using hp
        let pcell : Cell C.cs.permutation.columns.size C.usable :=
          (⟨p.1, hp'.1⟩, ⟨p.2, hp'.2⟩)
        refine ⟨pcell, ?_⟩
        change sigmaFunOfBij C h pcell = c'
        have hval := sigmaFunOfBij_val C h pcell
        have hpair : (C.σ (pcell.1.val, pcell.2.val)) =
            ((c'.1 : ℕ), (c'.2 : ℕ)) := by
          simpa [pcell] using hpσ
        have hpair' := hval.trans hpair
        exact Prod.ext (Fin.ext (congrArg Prod.fst hpair'))
          (Fin.ext (congrArg Prod.snd hpair'))⟩

/-- **On raw pairs, `sigmaPermOfBij` is `C.σ`.** -/
theorem sigmaPermOfBij_apply_val (C : Circuit F)
    (h : Set.BijOn C.σ C.permCells C.permCells)
    (c : Cell C.cs.permutation.columns.size C.usable) :
    (((sigmaPermOfBij C h c).1 : ℕ), ((sigmaPermOfBij C h c).2 : ℕ)) =
      C.σ ((c.1 : ℕ), (c.2 : ℕ)) :=
  sigmaFunOfBij_val C h c

/-- **The label of the image cell is the cell label `C.label` of the image pair.** -/
theorem cellLabel_sigmaPermOfBij (C : Circuit F)
    (h : Set.BijOn C.σ C.permCells C.permCells)
    (c : Cell C.cs.permutation.columns.size C.usable) :
    cellLabel C.δ C.ω (sigmaPermOfBij C h c) =
      C.label (C.σ ((c.1 : ℕ), (c.2 : ℕ))) := by
  -- Unfold both labels and apply the pair equality componentwise.
  simp only [cellLabel, Circuit.label]
  exact congrArg (fun q : ℕ × ℕ => C.δ ^ q.1 * C.ω ^ q.2)
    (sigmaPermOfBij_apply_val C h c)

/-- **Core's `PermutationOk` gives the cell permutation of `σ`.** -/
noncomputable def sigmaPerm (C : Circuit (Fr p)) (h : Midfall.Security.PermutationOk C) :
    Equiv.Perm (Cell C.cs.permutation.columns.size C.usable) :=
  sigmaPermOfBij C h.bij

/-- **`sigmaPerm` on raw pairs is `C.σ`.** -/
theorem sigmaPerm_apply_val (C : Circuit (Fr p)) (h : Midfall.Security.PermutationOk C)
    (c : Cell C.cs.permutation.columns.size C.usable) :
    (((sigmaPerm C h c).1 : ℕ), ((sigmaPerm C h c).2 : ℕ)) =
      C.σ ((c.1 : ℕ), (c.2 : ℕ)) :=
  rfl

/-- **The label of the image cell of `sigmaPerm` is `C.label (C.σ c)`.** -/
theorem cellLabel_sigmaPerm (C : Circuit (Fr p)) (h : Midfall.Security.PermutationOk C)
    (c : Cell C.cs.permutation.columns.size C.usable) :
    cellLabel C.δ C.ω (sigmaPerm C h c) =
      C.label (C.σ ((c.1 : ℕ), (c.2 : ℕ))) := by
  simp only [cellLabel, Circuit.label]
  exact congrArg (fun q : ℕ × ℕ => C.δ ^ q.1 * C.ω ^ q.2)
    (sigmaPerm_apply_val C h c)

/-- **A bijection of `permCells` gives layer C's `LabelsOk`.**

    * In words: if `C.σ` is a bijection of the usable cells and `C.δ` is non-zero with disjoint
      cosets, and the generator is a primitive `n`-th root, then the cell labels `δ^j ω^r` are
      the labelling predicate `LabelsOk` of layer C (`m =` columns, `u = C.usable`, `n = C.n`).
    * Hypotheses: `hω` (the generator), `hδ` and `hcos` (the coset condition of `PermutationOk`).
    * Does not say: anything about `σ` (only the type `µ` is needed).
    * Proof: the four fields; `usable ≤ n` is `Nat.sub_le`. -/
theorem labelsOk_of_bij (C : Circuit F) (hω : IsPrimitiveRoot C.ω C.n)
    (hδ : C.δ ≠ 0)
    (hcos : ∀ i, 0 < i → i < C.cs.permutation.columns.size → C.δ ^ (i * C.n) ≠ 1) :
    LabelsOk C.n C.cs.permutation.columns.size C.usable C.ω C.δ :=
  ⟨hω, usable_le_n C, hδ, hcos⟩

/-- **Core's `PermutationOk` gives layer C's `LabelsOk`** (with `DomainOk.primitive`). -/
theorem labelsOk_of_perm (C : Circuit (Fr p)) (hω : IsPrimitiveRoot C.ω C.n)
    (h : Midfall.Security.PermutationOk C) :
    LabelsOk C.n C.cs.permutation.columns.size C.usable C.ω C.δ :=
  labelsOk_of_bij C hω h.delta_ne_zero h.cosets

/-- **`KeyOf` gives layer C's `LabelsOk`** (its domain is primitive and its permutation is sound). -/
theorem labelsOk_of_keyOf {p : ℕ} [Fact (Nat.Prime p)] {C : Circuit (Fr p)}
    {Feat : Features} {τ : Fr p} {N : ℕ}
    {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)]
    [P : AdmissiblePairing G₁ G₂ Gₜ]
    {vk : VerifyingKey (Fr p) G₁}
    (hK : KeyOf (P := P) C Feat τ N vk) :
    LabelsOk C.n C.cs.permutation.columns.size C.usable C.ω C.δ :=
  labelsOk_of_perm C hK.domain.primitive hK.perm

/-- **The sigma polynomial of column `j` takes the label of `σ (j, r)` on row `r`.**

    * In words: `C.sigmaPoly j` interpolates `C.label (C.σ (j, r))` on the `n` rows `ω^r`, so on
      a domain row it evaluates to that label.
    * Hypotheses: `hω`, the generator has order `n`; `r < C.n`.
    * Does not say: anything off the domain.
    * Proof: `Lagrange.eval_interpolate_at_node`, the nodes being distinct (`IsPrimitiveRoot.pow_inj`). -/
theorem eval_sigmaPoly (C : Circuit F) (hω : IsPrimitiveRoot C.ω C.n) (j r : ℕ)
    (hr : r < C.n) :
    (C.sigmaPoly j).eval (C.ω ^ r) = C.label (C.σ (j, r)) := by
  -- The interpolation nodes `i ↦ ω^i, i < n` are injective.
  unfold Circuit.sigmaPoly
  have hinj : Set.InjOn (fun i => C.ω ^ i)
      (Finset.range C.n : Set ℕ) := fun a ha b hb hab =>
    hω.pow_inj (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
  exact Lagrange.eval_interpolate_at_node (fun r => C.label (C.σ (j, r))) hinj
    (Finset.mem_range.2 hr)

/-- **The sigma polynomial on a usable cell equals the cell label of its image under `sigmaPerm`**:
the `hsg` hypothesis of `perm_sound_polys`. -/
theorem sigmaPoly_eval_eq_cellLabel (C : Circuit F)
    (hω : IsPrimitiveRoot C.ω C.n)
    (h : Set.BijOn C.σ C.permCells C.permCells)
    (j : Fin C.cs.permutation.columns.size) (r : Fin C.usable) :
    (C.sigmaPoly (j : ℕ)).eval (C.ω ^ (r : ℕ)) =
      cellLabel C.δ C.ω (sigmaPermOfBij C h (j, r)) := by
  -- Evaluate the interpolation, then identify the label through the cell permutation.
  rw [eval_sigmaPoly C hω (j : ℕ) (r : ℕ) (lt_of_lt_of_le r.2 (usable_le_n C)),
    cellLabel_sigmaPermOfBij C h (j, r)]

/-- **The same from Core's `PermutationOk`.** -/
theorem sigmaPoly_eval_eq_cellLabel_of_perm (C : Circuit (Fr p))
    (hω : IsPrimitiveRoot C.ω C.n) (h : Midfall.Security.PermutationOk C)
    (j : Fin C.cs.permutation.columns.size) (r : Fin C.usable) :
    (C.sigmaPoly (j : ℕ)).eval (C.ω ^ (r : ℕ)) =
      cellLabel C.δ C.ω (sigmaPerm C h (j, r)) := by
  rw [eval_sigmaPoly C hω (j : ℕ) (r : ℕ) (lt_of_lt_of_le r.2 (usable_le_n C)),
    cellLabel_sigmaPerm C h (j, r)]

/-! ## Rust's `DELTA` separates the cosets (`frDelta_labelsOk`) -/

/-- The prime factor `254760293` of `r - 1` used to lower-bound the order of `frDelta`. -/
abbrev frDeltaFactor : ℕ := 254760293

/-- `frDeltaFactor` is prime.  Proof: `norm_num`. -/
theorem frDeltaFactor_prime : Nat.Prime frDeltaFactor := by
  norm_num [frDeltaFactor]

/-- **Rust's `DELTA` separates the cosets** of every power-of-two domain with fewer than
    `254760293` columns.

    * In words: for a domain of `2^k` rows generated by `ω`, any `u ≤ 2^k` usable rows and any
      `m ≤ 254760293` permutation columns, `LabelsOk (2^k) m u ω frDelta` holds; in particular
      the labels `frDelta^j · ω^r` of distinct cells are distinct (`cellLabel_injective`).
    * Hypotheses: `hω`, `ω` has order exactly `2^k`; `hu`, `u ≤ 2^k`; `hm`, at most
      `254760293` columns.
    * Does not say: the exact order of `frDelta` (it is `rOddPart`, which would need all prime
      factors of `r - 1`; the single factor below suffices).
    * Proof (research/02 §5.1): `frDelta = 7^(2^32)` (`frDelta_eq`), so
      `frDelta^rOddPart = 7^(2^32 · rOddPart) = 7^(r-1) = 1` (`ZMod.pow_card_sub_one_eq_one`),
      hence `orderOf frDelta ∣ rOddPart`; `rOddPart` is odd (`rOddPart_odd`), so the order is
      coprime to `2^k`. `frDelta^(rOddPart / 254760293) ≠ 1` by kernel computation and
      `254760293` prime force `254760293 ∣ orderOf frDelta`; then `LabelsOk.of_coprime`. -/
theorem frDelta_labelsOk {k m u : ℕ} {ω : Fr Midfall.Assumptions.r}
    (hω : IsPrimitiveRoot ω (2 ^ k)) (hu : u ≤ 2 ^ k) (hm : m ≤ frDeltaFactor) :
    LabelsOk (2 ^ k) m u ω Midfall.Assumptions.frDelta := by
  -- 1. `frDelta ≠ 0` and `frDelta ^ rOddPart = 1`.
  have h7 : (7 : Fr Midfall.Assumptions.r) ≠ 0 := by
    rw [Ne, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
    norm_num [Midfall.Assumptions.r, BLS12_381.scalarFieldSize]
  have hpow : Midfall.Assumptions.frDelta ^ Midfall.Assumptions.rOddPart = 1 := by
    rw [Midfall.Assumptions.frDelta_eq, ← pow_mul, ← Midfall.Assumptions.r_sub_one_eq]
    exact ZMod.pow_card_sub_one_eq_one h7
  have hδ : Midfall.Assumptions.frDelta ≠ 0 := by
    intro h0
    have := hpow
    rw [h0, zero_pow (by decide : Midfall.Assumptions.rOddPart ≠ 0)] at this
    exact zero_ne_one this
  -- 2. The order divides the odd part `rOddPart`, hence is coprime to `2^k`.
  have hdvd : orderOf Midfall.Assumptions.frDelta ∣ Midfall.Assumptions.rOddPart :=
    orderOf_dvd_of_pow_eq_one hpow
  have hodd : Midfall.Assumptions.rOddPart % 2 = 1 := Midfall.Assumptions.rOddPart_odd
  have hndvd2 : ¬ (2 ∣ orderOf Midfall.Assumptions.frDelta) := by
    intro h2
    have h2r : 2 ∣ Midfall.Assumptions.rOddPart := h2.trans hdvd
    have := Nat.dvd_iff_mod_eq_zero.1 h2r
    omega
  have hcop2 : Nat.Coprime (orderOf Midfall.Assumptions.frDelta) 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd).2 hndvd2).symm
  have hco : Nat.Coprime (orderOf Midfall.Assumptions.frDelta) (2 ^ k) :=
    hcop2.pow_right k
  -- 3. `254760293 ∣ orderOf frDelta`, from one kernel computation.
  have hp_pos : 0 < frDeltaFactor := frDeltaFactor_prime.pos
  have hnotone : Midfall.Assumptions.frDelta ^
      (Midfall.Assumptions.rOddPart / frDeltaFactor) ≠ 1 := by
    decide +kernel
  have hfactor_dvd : frDeltaFactor ∣ orderOf Midfall.Assumptions.frDelta := by
    -- If the prime did not divide the order, the order would divide `rOddPart / p`.
    have hp := frDeltaFactor_prime
    by_contra hnd
    have hcop : Nat.Coprime (orderOf Midfall.Assumptions.frDelta) frDeltaFactor :=
      (hp.coprime_iff_not_dvd).2 hnd |>.symm
    have hpq : frDeltaFactor ∣ Midfall.Assumptions.rOddPart :=
      Nat.dvd_of_mod_eq_zero (by decide)
    obtain ⟨q, hq⟩ := hpq
    have hOq : orderOf Midfall.Assumptions.frDelta ∣ q := by
      have hdvd_pq : orderOf Midfall.Assumptions.frDelta ∣ frDeltaFactor * q := by
        obtain ⟨c, hc⟩ := hdvd
        exact ⟨c, by rw [← hq]; exact hc⟩
      exact hcop.dvd_of_dvd_mul_left hdvd_pq
    have hdiv : Midfall.Assumptions.rOddPart / frDeltaFactor = q := by
      rw [hq, Nat.mul_div_cancel_left q hp_pos]
    have hpow1 : Midfall.Assumptions.frDelta ^
        (Midfall.Assumptions.rOddPart / frDeltaFactor) = 1 := by
      rw [hdiv]
      exact orderOf_dvd_iff_pow_eq_one.1 hOq
    exact hnotone hpow1
  have hOpos : 0 < orderOf Midfall.Assumptions.frDelta :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨Midfall.Assumptions.rOddPart, by omega, hpow⟩)
  have hle : frDeltaFactor ≤ orderOf Midfall.Assumptions.frDelta :=
    Nat.le_of_dvd hOpos hfactor_dvd
  -- 4. `LabelsOk.of_coprime` with `m ≤ frDeltaFactor ≤ orderOf frDelta`.
  exact LabelsOk.of_coprime hω hu hδ hco (hm.trans hle)

/-! ## Polynomials from row values (`exists_polys_of_rows`) -/

/-- **Row values are the values of polynomials of degree `< n`.**

    * In words: given arbitrary values `Z a t` on the rows `ω^t` for `t ≤ u < n`, there is a
      family of polynomials `z a` of degree `< n` taking the value `Z a t` at `ω^t` for all
      `t ≤ u`.
    * Hypotheses: `hω`, `ω` has order `n`; `hu`, `u < n`.
    * Does not say: anything about rows above `u` (the interpolation is free there) nor that the
      polynomials are unique when `u + 1 < n`.
    * Proof: `Lagrange.interpolate` on the `n` domain points, `Lagrange.degree_interpolate_lt`
      (nodes distinct by `hω.pow_inj`) and `Lagrange.eval_interpolate_at_node`. -/
theorem exists_polys_of_rows {n u : ℕ} {ω : F} (hω : IsPrimitiveRoot ω n) (hu : u < n)
    (Z : ℕ → ℕ → F) :
    ∃ z : ℕ → F[X], (∀ a, (z a).degree < n) ∧ ∀ a, ∀ t ≤ u, (z a).eval (ω ^ t) = Z a t := by
  -- Interpolate each `a` on the `n` rows.
  have hinj : Set.InjOn (fun i => ω ^ i) (Finset.range n : Set ℕ) := fun a ha b hb hab =>
    hω.pow_inj (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
  refine ⟨fun a => Lagrange.interpolate (Finset.range n) (fun i => ω ^ i) (fun t => Z a t),
    fun a => ?_, fun a t ht => ?_⟩
  · -- The interpolant has degree `< card (range n) = n`.
    simpa using Lagrange.degree_interpolate_lt (s := Finset.range n)
      (v := fun i => ω ^ i) (r := fun t => Z a t) hinj
  · -- It takes the value at each node `t < n` (`t ≤ u < n`).
    exact Lagrange.eval_interpolate_at_node (s := Finset.range n)
      (v := fun i => ω ^ i) (r := fun t => Z a t) hinj
      (Finset.mem_range.2 (lt_of_le_of_lt ht hu))

/-- **`exists_polys_of_rows` in `natDegree` form**: when `0 < n`, the degree bound is also a
    `natDegree` bound (`degree = ⊥` of the zero polynomial is still `< n`). -/
theorem natDegree_lt_of_degree_lt {p : F[X]} {n : ℕ} (hn : 0 < n) (h : p.degree < n) :
    p.natDegree < n := by
  by_cases hp : p = 0
  · subst hp
    simpa using hn
  · rw [degree_eq_natDegree hp] at h
    exact_mod_cast h

/-- **A family of row values gives a full `PermPolys` on the domain**, with the column and sigma
    polynomials interpolating their full `n`-row tables and the product polynomials interpolating
    the `u` usable rows; every polynomial has degree `< n` (`natDegree < n` when `0 < n`). -/
theorem exists_permPolys_of_rows {m n u : ℕ} {ω : F} (hω : IsPrimitiveRoot ω n) (hu : u < n)
    (v sg : Fin m → ℕ → F) (Z : ℕ → ℕ → F) :
    ∃ P : PermPolys F m,
      (∀ j, (P.col j).degree < n ∧ (P.sigma j).degree < n ∧
        ∀ r < n, (P.col j).eval (ω ^ r) = v j r ∧
          (P.sigma j).eval (ω ^ r) = sg j r) ∧
      (∀ a, (P.z a).degree < n ∧ ∀ t ≤ u, (P.z a).eval (ω ^ t) = Z a t) := by
  -- Interpolate `col`, `sigma` on the `n` rows and `z` by `exists_polys_of_rows`.
  have hinj : Set.InjOn (fun i => ω ^ i) (Finset.range n : Set ℕ) := fun a ha b hb hab =>
    hω.pow_inj (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
  obtain ⟨z, hzdeg, hzeval⟩ := exists_polys_of_rows hω hu Z
  let col : Fin m → F[X] := fun j =>
    Lagrange.interpolate (Finset.range n) (fun i => ω ^ i) (fun r => v j r)
  let sigma : Fin m → F[X] := fun j =>
    Lagrange.interpolate (Finset.range n) (fun i => ω ^ i) (fun r => sg j r)
  refine ⟨{ col := col, sigma := sigma, z := z }, ?_, ?_⟩
  · intro j
    have hcoldeg : (col j).degree < n := by
      dsimp only [col]
      have h := Lagrange.degree_interpolate_lt (s := Finset.range n)
        (v := fun i => ω ^ i) (r := fun r => v j r) hinj
      simpa using h
    have hsigdeg : (sigma j).degree < n := by
      dsimp only [sigma]
      have h := Lagrange.degree_interpolate_lt (s := Finset.range n)
        (v := fun i => ω ^ i) (r := fun r => sg j r) hinj
      simpa using h
    refine ⟨hcoldeg, hsigdeg, fun r hr => ?_⟩
    constructor
    · dsimp only [col]
      exact Lagrange.eval_interpolate_at_node (s := Finset.range n)
        (v := fun i => ω ^ i) (r := fun r => v j r) hinj (Finset.mem_range.2 hr)
    · dsimp only [sigma]
      exact Lagrange.eval_interpolate_at_node (s := Finset.range n)
        (v := fun i => ω ^ i) (r := fun r => sg j r) hinj (Finset.mem_range.2 hr)
  · intro a
    exact ⟨hzdeg a, hzeval a⟩

end Midfall.Security.Permutation
