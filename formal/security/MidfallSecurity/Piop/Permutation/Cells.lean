import Mathlib
import MidfallSecurity.Piop.Permutation.Local

/-!
# Cells, labels and copy constraints of the permutation argument (crude skeleton)

What this file is: the combinatorial layer of the permutation argument (R/02 §2, §5.1-5.2).
What it is for: the relation `CopySatisfied` and the label condition `LabelsOk` that the
soundness statement of `Count.lean` uses. Where it sits: imports Mathlib and `Local.lean`;
used by `Rows.lean`, `Count.lean`. Main declarations: `Cell`, `cellLabel`, `LabelsOk`,
`cellLabel_injective`, `CopySatisfied`, `Joins`, `JoinsOnly`, `copySatisfied_of_invariant`.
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

/-- **Different cells have different labels.**
    In words: under `LabelsOk`, `(j, r) ↦ δ^j ω^r` is injective on cells.
    Hypotheses: `h`, each field used once. Does not say: anything about rows `≥ u`.
    Proof: cancel `δ^min`, raise to the power `n` (`IsPrimitiveRoot.pow_eq_one`), `cosets` gives
    equal columns, then `IsPrimitiveRoot.pow_inj` gives equal rows. -/
theorem cellLabel_injective {n m u : ℕ} {ω δ : F} (h : LabelsOk n m u ω δ) :
    Function.Injective (cellLabel δ ω : Cell m u → F) := by
  -- Strategy: as in the docstring; `mul_left_cancel₀`, `mul_pow`, `← pow_mul`, `pow_inj`.
  sorry

/-- The labels as an embedding (the form ArkLib's `PermutationFingerprint` takes). -/
def cellEmb {n m u : ℕ} {ω δ : F} (h : LabelsOk n m u ω δ) : Cell m u ↪ F :=
  ⟨cellLabel δ ω, cellLabel_injective h⟩

/-- **A sufficient condition**: the order of `δ` is coprime to `n` and at least `m`.
    Proof: `orderOf_dvd_of_pow_eq_one`, `Nat.Coprime.dvd_of_dvd_mul_right`, `Nat.le_of_dvd`. -/
theorem LabelsOk.of_coprime {n m u : ℕ} {ω δ : F} (hω : IsPrimitiveRoot ω n) (hu : u ≤ n)
    (hδ : δ ≠ 0) (hco : Nat.Coprime (orderOf δ) n) (hm : m ≤ orderOf δ) :
    LabelsOk n m u ω δ := by
  -- Strategy: `δ^(i n) = 1 → orderOf δ ∣ i n → orderOf δ ∣ i → orderOf δ ≤ i < m`.
  sorry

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
  -- Strategy: `v ∘ τ ^ i = v` for all `i : ℤ` by `zpow_add_one`, `zpow_sub_one`.
  sorry

/-- **Step 3: invariance gives the copy constraints.**
    Hypotheses: `hτ` the key joins each constraint; `hv` invariance. Proof: `apply_eq_of_sameCycle`. -/
theorem copySatisfied_of_invariant {U V : Type*} {τ : Equiv.Perm U} {E : List (U × U)}
    {v : U → V} (hτ : Joins τ E) (hv : v ∘ τ = v) : CopySatisfied E v :=
  -- Proof: one cycle per constraint, and `v` is constant on cycles.
  fun e he => apply_eq_of_sameCycle hv (hτ e he)

/-- **The converse**, for completeness. Proof: induction on `Relation.EqvGen`, then `funext`. -/
theorem invariant_of_copySatisfied {U V : Type*} {τ : Equiv.Perm U} {E : List (U × U)}
    {v : U → V} (hτ : JoinsOnly τ E) (h : CopySatisfied E v) : v ∘ τ = v := by
  -- Strategy: `fun a b => v a = v b` is an equivalence containing `E`; apply at `c`, `τ c`.
  sorry

end Midfall.Security.Permutation
