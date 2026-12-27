import Mathlib
import MidfallSecurity.Piop.Permutation.Local

/-!
# Cells, labels and copy constraints of the permutation argument (crude skeleton)

What this file is: the combinatorial layer of the permutation argument (R/02 §2, §5.1-5.2).
What it is for: the relation `CopySatisfied` and the label condition `LabelsOk` that the
soundness statement of `Count.lean` uses. Where it sits: imports Mathlib and `Local.lean`;
used by `Rows.lean`, `Count.lean`. Main declarations: `Cell`, `cellLabel`, `LabelsOk`,
`cellLabel_injective`, `CopySatisfied`, `Joins`, `JoinsOnly`, `copySatisfied_of_invariant`,
and `labelsOk_zmod5` (labels of two real columns over `ZMod 5`, for non-vacuity).
How to read it: a cell is (position of a column in `cs.permutation.columns`, usable row).
What it does not do: it does not read the key; `Count.lean` ties sigma values to labels.
-/

set_option autoImplicit false

namespace Midfall.Security.Permutation

variable {F : Type} [Field F]

/-- A cell: the position `j < m` of a permutation column and a usable row `r < u`. -/
abbrev Cell (m u : ℕ) : Type := Fin m × Fin u

/-- The label `δ^j · ω^r` of cell `(j, r)` (`permutation.rs:260-277`). -/
def cellLabel (δ ω : F) {m u : ℕ} (c : Cell m u) : F := δ ^ (c.1 : ℕ) * ω ^ (c.2 : ℕ)

/-- The label on raw indices, as the row identities read it. -/
def labelFn (δ ω : F) {m : ℕ} (j : Fin m) (r : ℕ) : F := δ ^ (j : ℕ) * ω ^ r

/-- What the labels need to be pairwise distinct: `ω` of order `n`, `u ≤ n`, `δ ≠ 0`, and the
    cosets `δ^i · H` (`0 ≤ i < m`) pairwise disjoint. -/
structure LabelsOk (n m u : ℕ) (ω δ : F) : Prop where
  /-- `ω` has order exactly `n`. -/
  omega : IsPrimitiveRoot ω n
  /-- The usable rows are rows of the domain. -/
  rows : u ≤ n
  /-- `δ` is not zero. -/
  delta_ne_zero : δ ≠ 0
  /-- No power `δ^i`, `0 < i < m`, lies in the group of `n`-th roots of unity. -/
  cosets : ∀ i, 0 < i → i < m → δ ^ (i * n) ≠ 1

/-- `LabelsOk` can hold: no column, `ω = δ = 1`, one row. -/
example : LabelsOk (F := F) 1 0 0 1 1 :=
  ⟨IsPrimitiveRoot.one, Nat.zero_le _, one_ne_zero, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

section RealCells

/-- `5` is prime, so that `ZMod 5` is a field in the examples with real cells. -/
local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- **`LabelsOk` with real cells** (layer I's non-vacuity, SPEC §8 V1): over `ZMod 5`, a domain
    of `n = 2` rows with `ω = 4` (that is `-1`, of order exactly 2), two permutation columns
    with `δ = 2` (of order 4, so `δ ^ (1 · 2) = 4 ≠ 1`), and both rows usable (`u = 2`). The four
    labels `δ ^ j * ω ^ r` are `1, 4, 2, 3`, pairwise distinct as `cellLabel_injective` says.
    Used by the `PermutationOk` example of `Count.lean`.
    Proof: `IsPrimitiveRoot.mk_of_lt` with the one exponent `l = 1` to rule out; `cosets` has
    the one index `i = 1`; each fact is a computation in `ZMod 5` (`decide`). -/
theorem labelsOk_zmod5 : LabelsOk (F := ZMod 5) 2 2 2 4 2 := by
  refine ⟨IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) ?_, le_rfl, by decide, ?_⟩
  · intro l hl0 hl2
    interval_cases l
    decide
  · intro i hi0 hi2
    interval_cases i
    decide

/-- The labels of `labelsOk_zmod5` are those of four different cells: cell `(0, 1)` and cell
    `(1, 0)` (labels `4` and `2`) are told apart, as `cellLabel_injective` promises. -/
example : cellLabel (F := ZMod 5) 2 4 ((0, 1) : Cell 2 2) ≠ cellLabel 2 4 ((1, 0) : Cell 2 2) := by
  decide

end RealCells

/-- **Different cells have different labels.**
    In words: under `LabelsOk`, `(j, r) ↦ δ^j ω^r` is injective on cells.
    Hypotheses: `h`, each field used once. Does not say: anything about rows `≥ u`.
    Proof: cancel `δ^min`, raise to the power `n` (`IsPrimitiveRoot.pow_eq_one`), `cosets` gives
    equal columns, then `IsPrimitiveRoot.pow_inj` gives equal rows. -/
theorem cellLabel_injective {n m u : ℕ} {ω δ : F} (h : LabelsOk n m u ω δ) :
    Function.Injective (cellLabel δ ω : Cell m u → F) := by
  -- Strategy.
  -- 1. (`hcol`) Equal labels with columns `j ≤ j'` force `j = j'`: cancel `δ ^ j`
  --    (`mul_left_cancel₀`, `δ ≠ 0`), so `ω ^ r = δ ^ (j' - j) * ω ^ r'`; raise both sides to the
  --    power `n` (`mul_pow`, `← pow_mul`); `ω ^ n = 1` kills the `ω` factors and leaves
  --    `δ ^ ((j' - j) * n) = 1`, which `cosets` forbids unless `j' - j = 0`.
  -- 2. The two orders of `j`, `j'` (`le_total`) give equal columns.
  -- 3. Cancel `δ ^ j` again: `ω ^ r = ω ^ r'` with `r, r' < u ≤ n`, so `r = r'`
  --    (`IsPrimitiveRoot.pow_inj`).
  have hδ : ∀ k : ℕ, δ ^ k ≠ 0 := fun k => pow_ne_zero k h.delta_ne_zero
  have hωn : ∀ s : ℕ, (ω ^ s) ^ n = 1 := fun s => by
    rw [← pow_mul, mul_comm, pow_mul, h.omega.pow_eq_one, one_pow]
  -- Step 1.
  have hcol : ∀ j j' r r' : ℕ, j ≤ j' → j' < m → δ ^ j * ω ^ r = δ ^ j' * ω ^ r' → j = j' := by
    intro j j' r r' hjj hj' heq
    by_contra hne
    have hpos : 0 < j' - j := Nat.sub_pos_of_lt (lt_of_le_of_ne hjj hne)
    have hsplit : δ ^ j' = δ ^ j * δ ^ (j' - j) := by rw [← pow_add, Nat.add_sub_cancel' hjj]
    rw [hsplit, mul_assoc] at heq
    have h1 : ω ^ r = δ ^ (j' - j) * ω ^ r' := mul_left_cancel₀ (hδ j) heq
    have h2 : (ω ^ r) ^ n = (δ ^ (j' - j) * ω ^ r') ^ n := by rw [h1]
    rw [mul_pow, hωn r, hωn r', mul_one, ← pow_mul] at h2
    exact h.cosets (j' - j) hpos (lt_of_le_of_lt (Nat.sub_le _ _) hj') h2.symm
  rintro ⟨j, r⟩ ⟨j', r'⟩ heq
  simp only [cellLabel] at heq
  -- Step 2.
  have hj : (j : ℕ) = j' := by
    rcases le_total (j : ℕ) j' with hle | hle
    · exact hcol _ _ _ _ hle j'.2 heq
    · exact (hcol _ _ _ _ hle j.2 heq.symm).symm
  obtain rfl : j = j' := Fin.ext hj
  -- Step 3.
  have hr : ω ^ (r : ℕ) = ω ^ (r' : ℕ) := mul_left_cancel₀ (hδ j) heq
  exact Prod.ext rfl (Fin.ext (h.omega.pow_inj (lt_of_lt_of_le r.2 h.rows)
    (lt_of_lt_of_le r'.2 h.rows) hr))

/-- The labels as an embedding (the form ArkLib's `PermutationFingerprint` takes). -/
def cellEmb {n m u : ℕ} {ω δ : F} (h : LabelsOk n m u ω δ) : Cell m u ↪ F :=
  ⟨cellLabel δ ω, cellLabel_injective h⟩

/-- **A sufficient condition**: the order of `δ` is coprime to `n` and at least `m`.
    Proof: `orderOf_dvd_of_pow_eq_one`, `Nat.Coprime.dvd_of_dvd_mul_right`, `Nat.le_of_dvd`. -/
theorem LabelsOk.of_coprime {n m u : ℕ} {ω δ : F} (hω : IsPrimitiveRoot ω n) (hu : u ≤ n)
    (hδ : δ ≠ 0) (hco : Nat.Coprime (orderOf δ) n) (hm : m ≤ orderOf δ) :
    LabelsOk n m u ω δ := by
  -- Strategy: `δ^(i n) = 1 → orderOf δ ∣ i n → orderOf δ ∣ i → orderOf δ ≤ i < m`.
  refine ⟨hω, hu, hδ, fun i hi him hpow => ?_⟩
  have hdvd : orderOf δ ∣ i := hco.dvd_of_dvd_mul_right (orderOf_dvd_of_pow_eq_one hpow)
  have hle : orderOf δ ≤ i := Nat.le_of_dvd hi hdvd
  omega

/-- **The copy constraints hold** for the table `v`: each listed pair of cells carries one value. -/
def CopySatisfied {U V : Type*} (E : List (U × U)) (v : U → V) : Prop :=
  ∀ e ∈ E, v e.1 = v e.2

/-- **The key's permutation joins the cells of each constraint** (one cycle). -/
def Joins {U : Type*} (τ : Equiv.Perm U) (E : List (U × U)) : Prop :=
  ∀ e ∈ E, τ.SameCycle e.1 e.2

/-- **The key's permutation joins nothing else** (completeness direction only). -/
def JoinsOnly {U : Type*} (τ : Equiv.Perm U) (E : List (U × U)) : Prop :=
  ∀ c, Relation.EqvGen (fun a b => (a, b) ∈ E) c (τ c)

/-- A table that `τ` leaves unchanged is constant on each cycle of `τ`.
    Proof: `SameCycle` is `∃ i : ℤ, (τ ^ i) c = c'`; induction on `i` (`Int.induction_on`). -/
theorem apply_eq_of_sameCycle {U V : Type*} {τ : Equiv.Perm U} {v : U → V} (hv : v ∘ τ = v)
    {c c' : U} (h : τ.SameCycle c c') : v c = v c' := by
  -- Strategy: `v ∘ τ ^ i = v` for all `i : ℤ`, by induction on `i` (`Int.induction_on`, the
  -- statement quantified over the point so that the step can move it): `zpow_add_one` for a step
  -- up, `zpow_sub_one` and `τ (τ⁻¹ x) = x` for a step down. Then `SameCycle` is
  -- `∃ i : ℤ, (τ ^ i) c = c'`.
  have hpow : ∀ i : ℤ, ∀ x, v ((τ ^ i) x) = v x := by
    intro i
    refine Int.induction_on i ?_ ?_ ?_
    · intro x
      simp
    · intro k ih x
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
      exact congrFun hv x
    · intro k ih x
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
      have hx : v (τ (τ⁻¹ x)) = v (τ⁻¹ x) := congrFun hv (τ⁻¹ x)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at hx
      exact hx.symm
  obtain ⟨i, hi⟩ := h
  rw [← hi, hpow]

/-- **Step 3: invariance gives the copy constraints.**
    Hypotheses: `hτ` the key joins each constraint; `hv` invariance. Proof: `apply_eq_of_sameCycle`. -/
theorem copySatisfied_of_invariant {U V : Type*} {τ : Equiv.Perm U} {E : List (U × U)}
    {v : U → V} (hτ : Joins τ E) (hv : v ∘ τ = v) : CopySatisfied E v :=
  -- Proof: one cycle per constraint, and `v` is constant on cycles.
  fun e he => apply_eq_of_sameCycle hv (hτ e he)

/-- **The converse**, for completeness. Proof: induction on `Relation.EqvGen`, then `funext`. -/
theorem invariant_of_copySatisfied {U V : Type*} {τ : Equiv.Perm U} {E : List (U × U)}
    {v : U → V} (hτ : JoinsOnly τ E) (h : CopySatisfied E v) : v ∘ τ = v := by
  -- Strategy: `fun a b => v a = v b` is an equivalence containing `E`, so it contains the
  -- equivalence `E` generates (induction on `Relation.EqvGen`: `h` for a listed pair, then
  -- reflexivity, symmetry, transitivity); apply it at `c`, `τ c` (`hτ`) and use `funext`.
  have hgen : ∀ a b, Relation.EqvGen (fun a b => (a, b) ∈ E) a b → v a = v b := by
    intro a b hab
    induction hab with
    | rel x y hxy => exact h _ hxy
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  funext c
  exact (hgen c (τ c) (hτ c)).symm

end Midfall.Security.Permutation
