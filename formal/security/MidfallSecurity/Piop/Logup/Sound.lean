import MidfallSecurity.Piop.Logup.Core
import Mathlib.Data.ZMod.Basic

/-!
# Midfall.Security.Logup (Sound): the LogUp lookup argument on the rows, with its bad challenges

## What this file is
Crude skeleton (2026-12-24): the statements of items 1, 2, 4, 5, 6, 8 (satisfiability) and 9 of
layer D (`docs/security/research/00-layer-briefs.md`, section D), most proofs `sorry`.

## What it is for
The lookup part of T3: if the extracted tables violate a lookup, then `θ` or `β` lies in a set
fixed before it, whose size is counted here (`atMost_badTheta`, `atMost_badBeta`).

## Where it sits
Imports `Core.lean` (the algebraic core, proved) and `Local.lean` (the stand-in `AtMost`).
`Bridge.lean` links the row identities to the Reference's `lookupVals`.

## The main declarations
* `CountsInject`, `compress`, `compressPoly`, `atMost_compress_collision` (items 1, 2).
* `Rows`, `LookupSatisfied`, `SelectorBoolean`, `RowIdentities`, `badTheta`, `badBeta` (item 4).
* `lookup_sound` (disjunction form), `lookup_sound_order` (transcript order) (item 4).
* `atMost_badBetaVals_zmod`: over `ZMod p` no characteristic hypothesis is needed (item 1).
* Poles (item 5), the weighted statement and the cancelling example (item 6), satisfiability
  (item 8), the union over lookups (item 9).

## How to read it
Rows are natural numbers; `u` usable rows, `n` rows, `u < n`. Inputs are indexed by a finite type
`ι` (the parallel lookups), chunks by `γ`, `chunkOf j` is the chunk of input `j`. Tuples are lists,
compressed by Horner's rule as the verifier does.

## What it does not do
No expression semantics (Core's `Circuit.denote` is not yet available): the rows are given.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Finset

namespace Midfall.Security.Logup

/-- `5` is prime, for the small examples. -/
local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩
/-- `7` is prime, for the small examples. -/
local instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
/-- `11` is prime, for the small examples. -/
local instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

variable {K : Type*} [Field K] [DecidableEq K]

/-! ## 1. The characteristic hypothesis -/

/-- No positive count up to `L` is zero in `K`. -/
def CountsInject (K : Type*) [AddGroupWithOne K] (L : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ L → (k : K) ≠ 0

/-- Characteristic above `L` gives `CountsInject`. Proof: `CharP.cast_eq_zero_iff`, `Nat.le_of_dvd`. -/
theorem CountsInject.of_lt (p : ℕ) [CharP K p] {L : ℕ} (h : L < p) : CountsInject K L := by
  -- `(k : K) = 0` means `p ∣ k`, so `p ≤ k ≤ L < p`
  intro k hk hkL hz
  have hdvd : p ∣ k := (CharP.cast_eq_zero_iff K p k).1 hz
  exact absurd (Nat.le_of_dvd hk hdvd) (by omega)

/-- Counterexample: over `ZMod 2` two copies of `0`, table `1`, multiplicity `0`: the multiplied-out
    polynomial is zero although `0` is not in the table. -/
theorem crossPoly_char_counterexample :
    crossPoly univ (![0, 0] : Fin 2 → ZMod 2) 1 univ (![1] : Fin 1 → ZMod 2) ![0] = 0 := by
  -- strategy: `crossPoly` unfolds to `2 * X * (X + 1) - 0 = 0` in characteristic 2
  sorry

/-! ## 2. θ-compression -/

/-- Horner compression `fold(0, acc * θ + v)`, as `Logup.expressions` and `compT` compute it. -/
def compress (θ : K) (l : List K) : K := l.foldl (fun acc v => acc * θ + v) 0

/-- The compression as a polynomial in the challenge. -/
noncomputable def compressPoly (l : List K) : K[X] := l.foldl (fun acc v => acc * X + C v) 0

/-- Evaluating the polynomial is compressing. -/
theorem eval_compressPoly (θ : K) (l : List K) : (compressPoly l).eval θ = compress θ l := by
  -- strategy: generalise the accumulator, induction on `l`, `eval_add`, `eval_mul`
  sorry

/-- The compression polynomial has degree at most the length minus one. -/
theorem natDegree_compressPoly_le (l : List K) : (compressPoly l).natDegree ≤ l.length - 1 := by
  -- strategy: `coeff k = l.reverse.getD k 0` by reverse induction, `natDegree_le_iff_coeff_eq_zero`
  sorry

/-- Two lists of the same length with the same compression polynomial are equal. -/
theorem compressPoly_injective {l₁ l₂ : List K} (hlen : l₁.length = l₂.length)
    (h : compressPoly l₁ = compressPoly l₂) : l₁ = l₂ := by
  -- strategy: compare coefficients (`coeff k = l.reverse.getD k 0`), `List.ext_getElem`
  sorry

/-- **One-violation trick.** A tuple `a` outside the table `b i, i ∈ T` (same widths `w`) collides
    with a compressed table tuple for at most `(w - 1) * #T` challenges. -/
theorem atMost_compress_collision {τ : Type*} (T : Finset τ) (b : τ → List K) (a : List K) {w : ℕ}
    (hb : ∀ i ∈ T, (b i).length = w) (ha : a.length = w) (hne : ∀ i ∈ T, b i ≠ a) :
    AtMost {θ : K | ∃ i ∈ T, compress θ (b i) = compress θ a} ((w - 1) * #T) := by
  -- strategy: the set is in `⋃ i ∈ T, roots (compressPoly (b i) - compressPoly a)`; each is
  -- non-zero (`compressPoly_injective`) of degree `≤ w - 1`; `atMost_eval_crossPoly`-style root
  -- count with `card_roots'`, then `AtMost.biUnion`
  sorry

/-- Width uniformity cannot be dropped: `[0, 1]` and `[1]` compress alike for every `θ`. -/
example (θ : ZMod 5) : compress θ [0, 1] = compress θ [1] := by
  simp [compress]

/-! ## 3. The rows, the relation, the identities -/

/-- Row values of one lookup: selector, input tuples, table tuple. -/
structure Rows (K : Type*) (ι : Type*) where
  /-- selector on row `i` -/
  sel : ℕ → K
  /-- input tuple `j` on row `i` -/
  input : ℕ → ι → List K
  /-- table tuple on row `i` -/
  table : ℕ → List K

variable {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]

/-- The lookup relation (SPEC §5.4): on a usable row with selector `1`, every input tuple is the
    table tuple of some usable row. -/
def LookupSatisfied (u : ℕ) (R : Rows K ι) : Prop :=
  ∀ i < u, R.sel i = 1 → ∀ j, ∃ i' < u, R.input i j = R.table i'

/-- The selector is `0` or `1` on the usable rows (`KeyOf.boolean`). -/
def SelectorBoolean (u : ℕ) (R : Rows K ι) : Prop := ∀ i < u, R.sel i = 0 ∨ R.sel i = 1

/-- All tuples on the usable rows have width `w`. -/
def WidthUniform (u w : ℕ) (R : Rows K ι) : Prop :=
  (∀ i < u, ∀ j, (R.input i j).length = w) ∧ ∀ i < u, (R.table i).length = w

/-- The relation on field values: selected input values are table values. -/
def ValuesSatisfied (u : ℕ) (s : ℕ → K) (f : ℕ → ι → K) (t : ℕ → K) : Prop :=
  ∀ i < u, s i = 1 → ∀ j, ∃ i' < u, f i j = t i'

/-- The relation after compression by `θ`. -/
def CompressedSatisfied (u : ℕ) (R : Rows K ι) (θ : K) : Prop :=
  ValuesSatisfied u R.sel (fun i j => compress θ (R.input i j)) (fun i => compress θ (R.table i))

/-- **Bad `θ`**: the relation fails but holds after compression. A function of the rows only. -/
def badTheta (u : ℕ) (R : Rows K ι) : Set K :=
  {θ | ¬ LookupSatisfied u R ∧ CompressedSatisfied u R θ}

/-- **Count of bad `θ`: at most `(w - 1) * u`.** -/
theorem atMost_badTheta {u w : ℕ} {R : Rows K ι} (hw : WidthUniform u w R) :
    AtMost (badTheta u R) ((w - 1) * u) := by
  -- strategy: if the relation holds the set is empty; else pick a violating `(i₀, j₀)` and apply
  -- `atMost_compress_collision` with `T = range u`, `b = R.table`, `a = R.input i₀ j₀`
  sorry

/-- The inputs of chunk `c`. -/
def chunkSet (chunkOf : ι → γ) (c : γ) : Finset ι := univ.filter fun j => chunkOf j = c

/-- **The LogUp identities read on the rows** (R/03 §1.2): boundary on rows `0` and `u`, helper of
    each chunk on all `n` rows, accumulator on the usable rows. -/
structure RowIdentities (u n : ℕ) (chunkOf : ι → γ) (s : ℕ → K) (f : ℕ → ι → K) (t m : ℕ → K)
    (β : K) (h : γ → ℕ → K) (Z : ℕ → K) : Prop where
  /-- `Z_0 = 0` -/
  boundary_first : Z 0 = 0
  /-- `Z_u = 0` -/
  boundary_last : Z u = 0
  /-- `h_c · ∏ (f + β) = ∑_j ∏_{k ≠ j} (f_k + β)` on every row -/
  helper : ∀ c, ∀ i < n, h c i * ∏ j ∈ chunkSet chunkOf c, (f i j + β)
    = ∑ j ∈ chunkSet chunkOf c, ∏ k ∈ (chunkSet chunkOf c).erase j, (f i k + β)
  /-- `(Z_{i+1} - Z_i - s_i · ∑_c h_c) · (t_i + β) + m_i = 0` on the usable rows -/
  accumulator : ∀ i < u, (Z (i + 1) - Z i - s i * ∑ c, h c i) * (t i + β) + m i = 0

/-- **Bad `β`, on values**: the value relation fails, yet some helper and accumulator columns
    satisfy the row identities. A function of the data fixed before `β` (`s f t m`). -/
def badBetaVals (u n : ℕ) (chunkOf : ι → γ) (s : ℕ → K) (f : ℕ → ι → K) (t m : ℕ → K) : Set K :=
  {β | ¬ ValuesSatisfied u s f t ∧ ∃ h Z, RowIdentities u n chunkOf s f t m β h Z}

/-- **Bad `β`** for the rows `R`, the challenge `θ` and the multiplicities `m`. -/
def badBeta (u n : ℕ) (chunkOf : ι → γ) (R : Rows K ι) (θ : K) (m : ℕ → K) : Set K :=
  badBetaVals u n chunkOf R.sel (fun i j => compress θ (R.input i j))
    (fun i => compress θ (R.table i)) m

/-- The helper identity with no vanishing factor fixes the helper value (prototype, proved). -/
theorem helper_eq_sum_inv {J : Type*} [DecidableEq J] (S : Finset J) (g : J → K) (h : K)
    (hne : ∀ j ∈ S, g j ≠ 0)
    (hH : h * ∏ j ∈ S, g j = ∑ j ∈ S, ∏ k ∈ S.erase j, g k) : h = ∑ j ∈ S, (g j)⁻¹ := by
  -- factor the product out of each term, then cancel it
  have hprod : ∏ j ∈ S, g j ≠ 0 := prod_ne_zero_iff.2 hne
  have e : ∑ j ∈ S, ∏ k ∈ S.erase j, g k = (∑ j ∈ S, (g j)⁻¹) * ∏ j ∈ S, g j := by
    rw [sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_prod_erase S g hj, ← mul_assoc, inv_mul_cancel₀ (hne j hj), one_mul]
  rw [e] at hH
  exact mul_right_cancel₀ hprod hH

/-- Telescoping of a running sum that starts and ends at `0` (prototype, proved). -/
theorem sum_eq_zero_of_running_sum {G : Type*} [AddCommGroup G] {u : ℕ} (φ term : ℕ → G)
    (h0 : φ 0 = 0) (hstep : ∀ i < u, φ (i + 1) - φ i = term i) (hlast : φ u = 0) :
    ∑ i ∈ range u, term i = 0 :=
  -- `sum_range_sub`
  calc ∑ i ∈ range u, term i = ∑ i ∈ range u, (φ (i + 1) - φ i) :=
        sum_congr rfl fun i hi => (hstep i (mem_range.1 hi)).symm
    _ = φ u - φ 0 := sum_range_sub φ u
    _ = 0 := by rw [h0, hlast, sub_zero]

/-- **From the row identities to equal sums of fractions**, away from the poles. -/
theorem sum_fractions_eq_of_rows {u n : ℕ} (hu : u < n) {chunkOf : ι → γ} {s : ℕ → K}
    {f : ℕ → ι → K} {t m : ℕ → K} {β : K} {h : γ → ℕ → K} {Z : ℕ → K}
    (hrow : RowIdentities u n chunkOf s f t m β h Z)
    (hf : ∀ i < u, s i ≠ 0 → ∀ j, f i j + β ≠ 0) (ht : ∀ i < u, t i + β ≠ 0) :
    ∑ q ∈ range u ×ˢ (univ : Finset ι), s q.1 / (β + f q.1 q.2)
      = ∑ i ∈ range u, m i / (β + t i) := by
  -- strategy: `helper_eq_sum_inv` per chunk, `sum_fiberwise` over `chunkOf`, the accumulator step
  -- divided by `t i + β`, `sum_eq_zero_of_running_sum`, `sum_product` (prototype
  -- `sum_fractions_eq_of_rows`, one chunk)
  sorry

/-- **Count of bad `β`: at most `2 * (u * K + u) - 1`**, `K = #ι`, under a boolean selector and the
    characteristic bound. Multiplicities arbitrary. -/
theorem atMost_badBetaVals {u n : ℕ} (hu : u < n) (chunkOf : ι → γ) {s : ℕ → K}
    (f : ℕ → ι → K) (t m : ℕ → K) (hbool : ∀ i < u, s i = 0 ∨ s i = 1)
    (hchar : CountsInject K (u * Fintype.card ι)) :
    AtMost (badBetaVals u n chunkOf s f t m) (2 * (u * Fintype.card ι + u) - 1) := by
  -- strategy: a violating `(i₀, j₀)` gives different net weights at `f i₀ j₀`
  -- (`netWeight_ne_of_not_mem_finset` of the prototype, with `hbool`, `hchar`); prototype
  -- `exists_bad_finset` gives a `Finset` of poles and numerator roots of size `2 * #V - 1`
  -- containing the set (`sum_fractions_eq_of_rows`); `AtMost.of_subset_finset`
  sorry

/-- The count for the compressed rows. -/
theorem atMost_badBeta {u n : ℕ} (hu : u < n) (chunkOf : ι → γ) {R : Rows K ι} (θ : K)
    (m : ℕ → K) (hbool : SelectorBoolean u R) (hchar : CountsInject K (u * Fintype.card ι)) :
    AtMost (badBeta u n chunkOf R θ m) (2 * (u * Fintype.card ι + u) - 1) :=
  -- the values version at the compressed values
  atMost_badBetaVals hu chunkOf _ _ m hbool hchar

/-- **Over `ZMod p` the characteristic hypothesis is not needed**: when it fails, the bound is
    larger than the field. -/
theorem atMost_badBetaVals_zmod {p : ℕ} [Fact p.Prime] {u n : ℕ} (hu : u < n) (chunkOf : ι → γ)
    {s : ℕ → ZMod p} (f : ℕ → ι → ZMod p) (t m : ℕ → ZMod p)
    (hbool : ∀ i < u, s i = 0 ∨ s i = 1) :
    AtMost (badBetaVals u n chunkOf s f t m) (2 * (u * Fintype.card ι + u) - 1) := by
  -- strategy: if `u * K < p`, `atMost_badBetaVals` with `CountsInject.of_lt`; else
  -- `2 * (u * K + u) - 1 ≥ p = Fintype.card (ZMod p)` and `atMost_of_card_le`
  sorry

/-! ## 4. Soundness -/

/-- **LogUp soundness, T3 form.** If the row identities hold for the compressed rows, the lookup
    relation holds, or `θ` is bad, or `β` is bad. The content is in the two counts above. -/
theorem lookup_sound {u n : ℕ} {chunkOf : ι → γ} {R : Rows K ι} {θ β : K} {m : ℕ → K}
    {h : γ → ℕ → K} {Z : ℕ → K}
    (hrow : RowIdentities u n chunkOf R.sel (fun i j => compress θ (R.input i j))
      (fun i => compress θ (R.table i)) m β h Z) :
    LookupSatisfied u R ∨ θ ∈ badTheta u R ∨ β ∈ badBeta u n chunkOf R θ m := by
  -- by cases on the relation, then on the compressed relation
  by_cases hs : LookupSatisfied u R
  · exact .inl hs
  by_cases hc : CompressedSatisfied u R θ
  · exact .inr (.inl ⟨hs, hc⟩)
  · exact .inr (.inr ⟨hc, h, Z, hrow⟩)

/-- **LogUp soundness in transcript order** (rows, `θ`, `m`, `β`, then no `h`, `Z`). -/
theorem lookup_sound_order {u n w : ℕ} (hu : u < n) (chunkOf : ι → γ) {R : Rows K ι}
    (hw : WidthUniform u w R) (hbool : SelectorBoolean u R)
    (hchar : CountsInject K (u * Fintype.card ι)) (hviol : ¬ LookupSatisfied u R) :
    ∃ BadTheta : Set K, AtMost BadTheta ((w - 1) * u) ∧
      ∀ θ ∉ BadTheta, ∀ m : ℕ → K,
        ∃ BadBeta : Set K, AtMost BadBeta (2 * (u * Fintype.card ι + u) - 1) ∧
          ∀ β ∉ BadBeta, ∀ (h : γ → ℕ → K) (Z : ℕ → K),
            ¬ RowIdentities u n chunkOf R.sel (fun i j => compress θ (R.input i j))
              (fun i => compress θ (R.table i)) m β h Z := by
  -- the explicit bad sets `badTheta` and `badBeta`, with `lookup_sound`
  refine ⟨badTheta u R, atMost_badTheta hw, fun θ hθ m => ?_⟩
  refine ⟨badBeta u n chunkOf R θ m, atMost_badBeta hu chunkOf θ m hbool hchar,
    fun β hβ h Z hrow => ?_⟩
  rcases lookup_sound hrow with hs | hs | hs
  · exact hviol hs
  · exact hθ hs
  · exact hβ hs

/-! ## 5. Poles -/

/-- At a table pole `t_i + β = 0` the accumulator identity of row `i` says only `m_i = 0`. -/
theorem accumulator_at_table_pole {Z s t m : ℕ → K} {hs β : K} {i : ℕ} (hp : t i + β = 0) :
    (Z (i + 1) - Z i - s i * hs) * (t i + β) + m i = 0 ↔ m i = 0 := by
  -- the first product vanishes
  rw [hp, mul_zero, zero_add]

/-- At a repeated input pole (two vanishing factors) the helper identity holds for every `h`. -/
theorem helper_at_double_pole {J : Type*} [DecidableEq J] (S : Finset J) (g : J → K) (h : K)
    {j₁ j₂ : J} (h₁ : j₁ ∈ S) (h₂ : j₂ ∈ S) (hne : j₁ ≠ j₂) (hz₁ : g j₁ = 0) (hz₂ : g j₂ = 0) :
    h * ∏ j ∈ S, g j = ∑ j ∈ S, ∏ k ∈ S.erase j, g k := by
  -- both sides are zero: every product keeps `j₁` or `j₂` (`prod_eq_zero`)
  sorry

/-- At a simple input pole (one vanishing factor) the helper identity holds for no `h`. -/
theorem helper_at_simple_pole {J : Type*} [DecidableEq J] (S : Finset J) (g : J → K) (h : K)
    {j₀ : J} (h₀ : j₀ ∈ S) (hz : g j₀ = 0) (hothers : ∀ j ∈ S, j ≠ j₀ → g j ≠ 0) :
    h * ∏ j ∈ S, g j ≠ ∑ j ∈ S, ∏ k ∈ S.erase j, g k := by
  -- left side zero; right side is the one term `∏_{k ≠ j₀} g k ≠ 0`
  sorry

/-- The table pole is genuinely bad: over `ZMod 7`, one usable row looking up `3` in the table `1`,
    `m = 0`, `β = -1`: helper and accumulator columns exist. -/
example : ∃ (h : Fin 1 → ℕ → ZMod 7) (Z : ℕ → ZMod 7),
    RowIdentities 1 2 (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 1) (fun _ _ => 3) (fun _ => 1)
      (fun _ => 0) (-1) h Z := by
  -- `h = 1/2` on all rows, `Z = 0`; the accumulator row reads `m_0 = 0`
  sorry

/-! ## 6. Without a boolean selector: the weighted statement -/

/-- Weighted relation: for each value outside the table, the selectors of the inputs carrying it
    sum to zero. -/
def WeightedSatisfied (u : ℕ) (s : ℕ → K) (f : ℕ → ι → K) (t : ℕ → K) : Prop :=
  ∀ v, (∀ i' < u, t i' ≠ v) →
    ∑ q ∈ (range u ×ˢ (univ : Finset ι)).filter (fun q => f q.1 q.2 = v), s q.1 = 0

/-- Bad `β` for the weighted relation. -/
def badBetaWeighted (u n : ℕ) (chunkOf : ι → γ) (s : ℕ → K) (f : ℕ → ι → K) (t m : ℕ → K) :
    Set K :=
  {β | ¬ WeightedSatisfied u s f t ∧ ∃ h Z, RowIdentities u n chunkOf s f t m β h Z}

/-- **Weighted count, no selector or characteristic hypothesis.** -/
theorem atMost_badBetaWeighted {u n : ℕ} (hu : u < n) (chunkOf : ι → γ) (s : ℕ → K)
    (f : ℕ → ι → K) (t m : ℕ → K) :
    AtMost (badBetaWeighted u n chunkOf s f t m) (2 * (u * Fintype.card ι + u) - 1) := by
  -- strategy: as `atMost_badBetaVals`, the differing net weight is given directly
  sorry

/-- With a boolean selector and the characteristic bound, the weighted relation is the relation. -/
theorem valuesSatisfied_of_weighted {u : ℕ} {s : ℕ → K} {f : ℕ → ι → K} {t : ℕ → K}
    (hbool : ∀ i < u, s i = 0 ∨ s i = 1) (hchar : CountsInject K (u * Fintype.card ι))
    (hw : WeightedSatisfied u s f t) : ValuesSatisfied u s f t := by
  -- the weight at a selected out-of-table value is a positive count `≤ u * K`, non-zero
  sorry

/-- **Booleanity cannot be dropped.** Over `ZMod 11`, selectors `1, -1` on two rows looking up
    `3` in the table `1` with `m = 0`: the relation fails and every `β` that is no pole is bad. -/
theorem selector_counterexample (β : ZMod 11) (h3 : β + 3 ≠ 0) (h1 : β + 1 ≠ 0) :
    ¬ ValuesSatisfied 2 (fun i => if i = 0 then 1 else -1) (fun _ (_ : Fin 1) => (3 : ZMod 11))
        (fun _ => 1) ∧
      ∃ (h : Fin 1 → ℕ → ZMod 11) (Z : ℕ → ZMod 11),
        RowIdentities 2 3 (fun _ : Fin 1 => (0 : Fin 1)) (fun i => if i = 0 then 1 else -1)
          (fun _ _ => 3) (fun _ => 1) (fun _ => 0) β h Z := by
  -- `h = 1/(3 + β)`, `Z = 0, 1/(3 + β), 0`
  sorry

/-! ## 7. Satisfiability (the converse, non-vacuity) -/

/-- **The identities can be met when the relation holds**: some `m`, chosen before `β`, works for
    every `β` that is no pole of any row. -/
theorem rowIdentities_exists {u n : ℕ} (hu : u < n) (chunkOf : ι → γ) {s : ℕ → K}
    {f : ℕ → ι → K} {t : ℕ → K} (hbool : ∀ i < u, s i = 0 ∨ s i = 1) (hchar : CountsInject K u)
    (hsat : ValuesSatisfied u s f t) :
    ∃ m : ℕ → K, ∀ β : K, (∀ i < n, ∀ j, f i j + β ≠ 0) → (∀ i < u, t i + β ≠ 0) →
      ∃ (h : γ → ℕ → K) (Z : ℕ → K), RowIdentities u n chunkOf s f t m β h Z := by
  -- strategy: normalised multiplicities `m i = (∑ selected inputs equal to t i) / #{i' | t i' = t i}`,
  -- `h c i = ∑_{j ∈ chunk c} 1/(f i j + β)`, `Z` the running sum; `Z u = 0` by `sum_fiberwise`
  sorry

/-! ## 8. Several lookups: `θ` and `β` are shared -/

/-- **Union over the lookups of a key.** If every lookup's row identities hold, every lookup is
    satisfied, or `θ` is bad for one of them, or `β` is. -/
theorem lookups_sound {L : Type*} {u n : ℕ} {chunkOf : L → ι → γ} {R : L → Rows K ι} {θ β : K}
    {m : L → ℕ → K} {h : L → γ → ℕ → K} {Z : L → ℕ → K}
    (hrow : ∀ l, RowIdentities u n (chunkOf l) (R l).sel (fun i j => compress θ ((R l).input i j))
      (fun i => compress θ ((R l).table i)) (m l) β (h l) (Z l)) :
    (∀ l, LookupSatisfied u (R l)) ∨ θ ∈ ⋃ l, badTheta u (R l) ∨
      β ∈ ⋃ l, badBeta u n (chunkOf l) (R l) θ (m l) := by
  -- one violated lookup suffices: `lookup_sound` for it
  by_cases hall : ∀ l, LookupSatisfied u (R l)
  · exact .inl hall
  · simp only [not_forall] at hall
    obtain ⟨l, hl⟩ := hall
    rcases lookup_sound (hrow l) with hs | hs | hs
    · exact absurd hs hl
    · exact .inr (.inl (Set.mem_iUnion.2 ⟨l, hs⟩))
    · exact .inr (.inr (Set.mem_iUnion.2 ⟨l, hs⟩))

/-- **Count of the union**: the per-lookup counts add up. -/
theorem atMost_iUnion_lookups {L : Type*} (I : Finset L) {bad : L → Set K} {d : L → ℕ}
    (h : ∀ l ∈ I, AtMost (bad l) (d l)) : AtMost (⋃ l ∈ I, bad l) (∑ l ∈ I, d l) :=
  -- the union bound of `Local.lean`
  AtMost.biUnion I h

end Midfall.Security.Logup
