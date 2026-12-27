import MidfallSecurity.Piop.Logup.Core
import Mathlib.Data.ZMod.Basic

/-!
# Midfall.Security.Logup (Sound): the LogUp lookup argument on the rows, with its bad challenges

## What this file is
The statements of items 1, 2, 4, 5, 6, 8 (satisfiability) and 9 of layer D
(`docs/security/research/00-layer-briefs.md`, section D), written 2026-12-24, all proved
2026-12-27 (no `sorry`).

## What it is for
The lookup part of T3: if the extracted tables violate a lookup, then `θ` or `β` lies in a set
fixed before it, whose size is counted here (`atMost_badTheta`, `atMost_badBeta`).

## Where it sits
Imports `Core.lean` (the algebraic core, proved), hence `Local.lean` and Core's `AtMost`.
`Bridge.lean` links the row identities to the Reference's `lookupVals`.

## The main declarations
* `CountsInject`, `compress`, `compressPoly`, `atMost_compress_collision` (items 1, 2).
* `sum_fractions_eq_of_rows`, `netWeight_ne_of_not_mem_finset`,
  `atMost_rowIdentities_of_netWeight_ne`: the row identities, read as sums of fractions, and the
  count of `β` that admit them once two net weights differ.
* `Rows`, `LookupSatisfied`, `SelectorBoolean`, `RowIdentities`, `badTheta`, `badBeta` (item 4).
* `lookup_sound` (disjunction form), `lookup_sound_order` (transcript order) (item 4).
* `atMost_badBetaVals_zmod`: over `ZMod p` no characteristic hypothesis is needed (item 1).
* Poles (item 5), the weighted statement and the cancelling example (item 6), satisfiability
  (item 8: `exists_multiplicities_sum`, `rowIdentities_exists`), the union over lookups (item 9).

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
  -- `crossPoly` unfolds to `(X + X) * (X + 1) - 0 * (X * X)`; `X + X = 2 * X = 0` in
  -- characteristic 2
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    have := CharP.cast_eq_zero (ZMod 2)[X] 2
    simpa using this
  have e0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hXX : (X : (ZMod 2)[X]) + X = 0 := by rw [← two_mul, h2, zero_mul]
  simp [crossPoly, logNum, logDen, Fin.sum_univ_two, e0, e1, hXX]

/-! ## 2. θ-compression -/

/-- Horner compression `fold(0, acc * θ + v)`, as `Logup.expressions` and `compT` compute it. -/
def compress (θ : K) (l : List K) : K := l.foldl (fun acc v => acc * θ + v) 0

/-- The compression as a polynomial in the challenge. -/
noncomputable def compressPoly (l : List K) : K[X] := l.foldl (fun acc v => acc * X + C v) 0

/-- Evaluating the polynomial is compressing. -/
theorem eval_compressPoly (θ : K) (l : List K) : (compressPoly l).eval θ = compress θ l := by
  -- generalise the accumulator: a polynomial accumulator evaluating to `a` stays in step with
  -- the field accumulator `a`; induction on `l`
  have key : ∀ (P : K[X]) (a : K), P.eval θ = a →
      (l.foldl (fun acc v => acc * X + C v) P).eval θ = l.foldl (fun acc v => acc * θ + v) a := by
    induction l with
    | nil => intro P a h; simpa using h
    | cons v l ih =>
      intro P a h
      simp only [List.foldl_cons]
      exact ih _ _ (by simp [h])
  exact key 0 0 (by simp)

/-- The compression polynomial has degree at most the length minus one. -/
theorem natDegree_compressPoly_le (l : List K) : (compressPoly l).natDegree ≤ l.length - 1 := by
  -- each step multiplies by `X` and adds a constant, so it raises the degree bound by one; the
  -- first step starts from the constant `C v` of degree `0`
  have key : ∀ (l : List K) (P : K[X]) (d : ℕ), P.natDegree ≤ d →
      (l.foldl (fun acc v => acc * X + C v) P).natDegree ≤ d + l.length := by
    intro l
    induction l with
    | nil => intro P d h; simpa using h
    | cons v l ih =>
      intro P d h
      simp only [List.foldl_cons, List.length_cons]
      have h1 : (P * X + C v).natDegree ≤ d + 1 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans
          (by rw [natDegree_X]; omega)) (by rw [natDegree_C]; omega))
      have := ih _ _ h1
      omega
  cases l with
  | nil => simp [compressPoly]
  | cons v l =>
    have h0 : ((0 : K[X]) * X + C v).natDegree ≤ 0 := by simp
    have := key l _ 0 h0
    simp only [compressPoly, List.foldl_cons, List.length_cons]
    omega

/-- Two lists of the same length with the same compression polynomial are equal. -/
theorem compressPoly_injective {l₁ l₂ : List K} (hlen : l₁.length = l₂.length)
    (h : compressPoly l₁ = compressPoly l₂) : l₁ = l₂ := by
  -- read the lists backwards: `compressPoly l` is the right fold `g` of `l.reverse`, with
  -- `g (v :: r) = g r * X + C v`. The constant coefficient gives the head; cancelling `X` gives
  -- the tail; induction on the reversed lists
  have hrev : ∀ l : List K,
      compressPoly l = l.reverse.foldr (fun v acc => acc * X + C v) 0 := by
    intro l
    rw [List.foldr_reverse]
    rfl
  have ginj : ∀ r₁ r₂ : List K, r₁.length = r₂.length →
      r₁.foldr (fun v acc => acc * X + C v) 0 = r₂.foldr (fun v acc => acc * X + C v) 0 →
      r₁ = r₂ := by
    intro r₁
    induction r₁ with
    | nil =>
      intro r₂ hl _
      cases r₂ with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons v₁ r₁ ih =>
      intro r₂ hl hg
      cases r₂ with
      | nil => simp at hl
      | cons v₂ r₂ =>
        simp only [List.foldr_cons] at hg
        have hv : v₁ = v₂ := by
          have := congrArg (fun P => P.coeff 0) hg
          simpa using this
        subst hv
        have hP := mul_right_cancel₀ X_ne_zero (add_right_cancel hg)
        rw [ih r₂ (by simpa using hl) hP]
  rw [hrev, hrev] at h
  exact List.reverse_injective (ginj _ _ (by simpa using hlen) h)

/-- **One-violation trick.** A tuple `a` outside the table `b i, i ∈ T` (same widths `w`) collides
    with a compressed table tuple for at most `(w - 1) * #T` challenges.

    * In words: compressing by `θ` merges a tuple outside the table with a table tuple for few `θ`.
    * Hypotheses: `hb`, `ha`, common width `w`; `hne`, `a` is no table tuple.
    * Does not say: anything for tuples of different widths.
    * Proof: each collision set is the root set of the non-zero polynomial
      `compressPoly (b i) - compressPoly a` of degree `≤ w - 1` (Core
      `atMost_roots_of_natDegree_le`); union bound over `T`. -/
theorem atMost_compress_collision {τ : Type*} (T : Finset τ) (b : τ → List K) (a : List K) {w : ℕ}
    (hb : ∀ i ∈ T, (b i).length = w) (ha : a.length = w) (hne : ∀ i ∈ T, b i ≠ a) :
    AtMost {θ : K | ∃ i ∈ T, compress θ (b i) = compress θ a} ((w - 1) * #T) := by
  -- for each `i`, the collisions with `b i` are the roots of `compressPoly (b i) - compressPoly a`,
  -- non-zero (`compressPoly_injective`) of degree `≤ w - 1` (Core `atMost_roots_of_natDegree_le`);
  -- then the union bound over `T` (Core `AtMost.biUnion`)
  have hi : ∀ i ∈ T, AtMost {θ : K | compress θ (b i) = compress θ a} (w - 1) := by
    intro i hiT
    have hP : compressPoly (b i) - compressPoly a ≠ 0 := sub_ne_zero.2 fun h =>
      hne i hiT (compressPoly_injective (by rw [hb i hiT, ha]) h)
    have hdeg : (compressPoly (b i) - compressPoly a).natDegree ≤ w - 1 :=
      (natDegree_sub_le _ _).trans (max_le
        ((natDegree_compressPoly_le _).trans (by rw [hb i hiT]))
        ((natDegree_compressPoly_le _).trans (by rw [ha])))
    refine (atMost_roots_of_natDegree_le hP hdeg).mono ?_ le_rfl
    intro θ hθ
    simp only [Set.mem_ofPred_eq, eval_sub, eval_compressPoly] at hθ ⊢
    rw [hθ, sub_self]
  refine (AtMost.biUnion T hi).mono ?_ ?_
  · rintro θ ⟨i, hiT, h⟩
    exact Set.mem_biUnion hiT h
  · rw [sum_const, smul_eq_mul, mul_comm]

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

/-- **Count of bad `θ`: at most `(w - 1) * u`.**

    * In words: if the lookup relation fails on the tuples, at most `(w - 1) * u` challenges `θ`
      make it hold after compression.
    * Hypotheses: `hw`, every tuple on a usable row has width `w` (else see the `example` above).
    * Does not say: anything when the relation holds (the set is then empty).
    * Proof: one violating input tuple suffices (`atMost_compress_collision` with the `u` table
      tuples). -/
theorem atMost_badTheta {u w : ℕ} {R : Rows K ι} (hw : WidthUniform u w R) :
    AtMost (badTheta u R) ((w - 1) * u) := by
  -- if the relation holds the set is empty; else pick a violating `(i₀, j₀)` and apply
  -- `atMost_compress_collision` with `T = range u`, `b = R.table`, `a = R.input i₀ j₀`: a bad `θ`
  -- makes the compressed input of `(i₀, j₀)` collide with some compressed table tuple
  by_cases hs : LookupSatisfied u R
  · refine (atMost_empty _).mono ?_ le_rfl
    intro θ hθ
    exact hθ.1 hs
  · simp only [LookupSatisfied, not_forall, not_exists, not_and] at hs
    obtain ⟨i₀, hi₀, hsel, j₀, hnot⟩ := hs
    have h := atMost_compress_collision (range u) R.table (R.input i₀ j₀) (w := w)
      (fun i hi => hw.2 i (mem_range.1 hi)) (hw.1 i₀ hi₀ j₀)
      (fun i hi he => hnot i (mem_range.1 hi) he.symm)
    rw [card_range] at h
    refine h.mono ?_ le_rfl
    rintro θ ⟨_, hc⟩
    obtain ⟨i', hi', heq⟩ := hc i₀ hi₀ hsel j₀
    exact ⟨i', mem_range.2 hi', heq.symm⟩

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

/-- **From the row identities to equal sums of fractions**, away from the poles.

    * In words: if the boundary, helper and accumulator identities hold and `β` is no pole of a
      selected input nor of a usable table row, then
      `∑_{selected cells} s / (β + f) = ∑_{usable rows} m / (β + t)`.
    * Hypotheses: `hu`, `u < n`; `hrow`; `hf`, `ht`, no pole.
    * Does not say: anything at a pole.
    * Proof: per row, helpers are sums of inverses; the accumulator step is the row term; the
      running sum telescopes. -/
theorem sum_fractions_eq_of_rows {u n : ℕ} (hu : u < n) {chunkOf : ι → γ} {s : ℕ → K}
    {f : ℕ → ι → K} {t m : ℕ → K} {β : K} {h : γ → ℕ → K} {Z : ℕ → K}
    (hrow : RowIdentities u n chunkOf s f t m β h Z)
    (hf : ∀ i < u, s i ≠ 0 → ∀ j, f i j + β ≠ 0) (ht : ∀ i < u, t i + β ≠ 0) :
    ∑ q ∈ range u ×ˢ (univ : Finset ι), s q.1 / (β + f q.1 q.2)
      = ∑ i ∈ range u, m i / (β + t i) := by
  -- per usable row: on a selected row no input factor vanishes, so each helper is the sum of the
  -- inverses of its chunk (`helper_eq_sum_inv`), and the chunks together give all the inputs
  -- (`sum_fiberwise` over `chunkOf`); on an unselected row both sides are `0`. The accumulator
  -- step divided by `t i + β` is then the row term; the running sum telescopes to `0`
  -- (`sum_eq_zero_of_running_sum`). Prototype `sum_fractions_eq_of_rows`, one chunk.
  have hrowsum : ∀ i < u, s i * ∑ c, h c i = ∑ j, s i / (β + f i j) := by
    intro i hi
    by_cases hsi : s i = 0
    · simp [hsi]
    · have hc : ∀ c, h c i = ∑ j ∈ chunkSet chunkOf c, (f i j + β)⁻¹ := fun c =>
        helper_eq_sum_inv _ (fun j => f i j + β) (h c i) (fun j _ => hf i hi hsi j)
          (hrow.helper c i (hi.trans hu))
      rw [sum_congr rfl fun c _ => hc c]
      simp only [chunkSet]
      rw [sum_fiberwise, mul_sum]
      exact sum_congr rfl fun j _ => by rw [div_eq_mul_inv, add_comm]
  have hstep : ∀ i < u, Z (i + 1) - Z i = ∑ j, s i / (β + f i j) - m i / (β + t i) := by
    intro i hi
    have hA := hrow.accumulator i hi
    have e : m i / (β + t i) = -(Z (i + 1) - Z i - s i * ∑ c, h c i) := by
      rw [div_eq_iff (by rw [add_comm]; exact ht i hi)]
      linear_combination hA
    rw [e, ← hrowsum i hi]
    ring
  have := sum_eq_zero_of_running_sum Z _ hrow.boundary_first hstep hrow.boundary_last
  rw [sum_sub_distrib, sub_eq_zero] at this
  rw [sum_product]
  exact this

/-- **The net weights differ at a selected value outside the table.** With a boolean selector the
    weight of the inputs at the value `f j₀` is the number of selected inputs carrying it, cast into
    `K`: positive and at most `#S`, hence non-zero under the characteristic bound; the table side
    is an empty sum.

    * In words: if input `j₀` is selected and its value is no table value, the selected inputs
      carrying that value do not weigh the same as the table rows carrying it.
    * Hypotheses: `hs`, the selector is `0` or `1` on `S`; `hchar`, no positive count up to `#S` is
      zero in `K`; `hjS`, `hj₀`, `hnot`, the selected input outside the table.
    * Does not say: anything about the multiplicities `m`, which are arbitrary.
    * Proof: rewrite the left sum as the cast of a cardinality (`card_filter`); the right filter is
      empty. Prototype `netWeight_ne_of_not_mem_finset`. -/
theorem netWeight_ne_of_not_mem_finset {ι' κ : Type*} (S : Finset ι') (T : Finset κ)
    {s f : ι' → K} {t : κ → K} (m : κ → K) (hs : ∀ j ∈ S, s j = 0 ∨ s j = 1)
    (hchar : CountsInject K #S)
    {j₀ : ι'} (hjS : j₀ ∈ S) (hj₀ : s j₀ = 1) (hnot : ∀ i ∈ T, t i ≠ f j₀) :
    ∑ j ∈ S with f j = f j₀, s j ≠ ∑ i ∈ T with t i = f j₀, m i := by
  -- the left side is a count of selected inputs, the right side is empty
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

/-- **Differing net weights leave few `β` at which the row identities can be met.**

    * In words: if, at some value `v`, the selectors of the inputs (on the usable rows) carrying
      `v` do not add up to the multiplicities of the usable table rows carrying `v`, then at most
      `2 * (u * #ι + u) - 1` challenges `β` admit helper and accumulator columns satisfying the row
      identities. Selectors and multiplicities are arbitrary field elements.
    * Hypotheses: `hu`, `u < n` (the helpers are read on the usable rows); `hv`, the weights differ.
    * Does not say: which `β` are bad; the poles are all counted as bad.
    * Proof: `exists_bad_finset` (Core) with the cells `range u ×ˢ univ` against the table rows
      `range u` gives a `Finset` of at most `2 * #V - 1` challenges, `#V ≤ u * #ι + u`, outside of
      which there is no pole and the two sums of fractions differ; `sum_fractions_eq_of_rows` says
      the row identities would make them equal. -/
theorem atMost_rowIdentities_of_netWeight_ne {u n : ℕ} (hu : u < n) (chunkOf : ι → γ)
    (s : ℕ → K) (f : ℕ → ι → K) (t m : ℕ → K) {v : K}
    (hv : ∑ q ∈ range u ×ˢ (univ : Finset ι) with f q.1 q.2 = v, s q.1
      ≠ ∑ i ∈ range u with t i = v, m i) :
    AtMost {β : K | ∃ h Z, RowIdentities u n chunkOf s f t m β h Z}
      (2 * (u * Fintype.card ι + u) - 1) := by
  -- the explicit bad set of `exists_bad_finset`, and the row reading outside it
  obtain ⟨Bad, hcard, hBad⟩ := exists_bad_finset (range u ×ˢ (univ : Finset ι))
    (fun q => f q.1 q.2) (fun q => s q.1) (range u) t m v hv
  refine AtMost.of_subset_finset Bad (fun β hβ => ?_) ?_
  · by_contra hβB
    obtain ⟨h, Z, hrow⟩ := hβ
    obtain ⟨h1, h2, h3⟩ := hBad β hβB
    exact h3 (sum_fractions_eq_of_rows hu hrow
      (fun i hi _ j => by
        rw [add_comm]
        exact h1 (i, j) (mem_product.2 ⟨mem_range.2 hi, mem_univ _⟩))
      (fun i hi => by
        rw [add_comm]
        exact h2 i (mem_range.2 hi)))
  · have hV : #((range u ×ˢ (univ : Finset ι)).image (fun q => f q.1 q.2) ∪ (range u).image t)
        ≤ u * Fintype.card ι + u :=
      (card_union_le _ _).trans (add_le_add
        (card_image_le.trans (by rw [card_product, card_range, card_univ]))
        (card_image_le.trans (by rw [card_range])))
    omega

/-- **Count of bad `β`: at most `2 * (u * K + u) - 1`**, `K = #ι`, under a boolean selector and the
    characteristic bound. Multiplicities arbitrary.

    * In words: if some selected input value on a usable row is no usable table value, then
      whatever the multiplicities committed before `β`, at most `2 * (u * K + u) - 1` challenges
      `β` admit helper and accumulator columns satisfying the row identities.
    * Hypotheses: `hu`, `u < n`; `hbool`, the selector is boolean on the usable rows; `hchar`, no
      positive count up to `u * K` vanishes in `K` (Haböck 2022/1530, Lemma 5: characteristic
      above the number of looked-up values).
    * Does not say: anything when the relation holds (the set is then empty).
    * Proof: a violation gives different net weights (`netWeight_ne_of_not_mem_finset`), then
      `atMost_rowIdentities_of_netWeight_ne`: `#V ≤ u * K + u` poles and `#V - 1` roots. -/
theorem atMost_badBetaVals {u n : ℕ} (hu : u < n) (chunkOf : ι → γ) {s : ℕ → K}
    (f : ℕ → ι → K) (t m : ℕ → K) (hbool : ∀ i < u, s i = 0 ∨ s i = 1)
    (hchar : CountsInject K (u * Fintype.card ι)) :
    AtMost (badBetaVals u n chunkOf s f t m) (2 * (u * Fintype.card ι + u) - 1) := by
  -- if the relation holds the set is empty; else a violating `(i₀, j₀)` gives different net
  -- weights at `f i₀ j₀` (`netWeight_ne_of_not_mem_finset`, with `hbool` and `hchar`), and
  -- `atMost_rowIdentities_of_netWeight_ne` counts the `β` that admit row identities
  by_cases hsat : ValuesSatisfied u s f t
  · exact (atMost_empty _).mono (fun β hβ => hβ.1 hsat) le_rfl
  · simp only [ValuesSatisfied, not_forall, not_exists, not_and] at hsat
    obtain ⟨i₀, hi₀, hsel, j₀, hnot⟩ := hsat
    have hScard : #(range u ×ˢ (univ : Finset ι)) = u * Fintype.card ι := by
      rw [card_product, card_range, card_univ]
    have hv := netWeight_ne_of_not_mem_finset (range u ×ˢ (univ : Finset ι)) (range u)
      (s := fun q => s q.1) (f := fun q => f q.1 q.2) (t := t) m
      (fun q hq => hbool q.1 (mem_range.1 (mem_product.1 hq).1))
      (fun k hk hkL => hchar k hk (hScard ▸ hkL))
      (j₀ := (i₀, j₀)) (mem_product.2 ⟨mem_range.2 hi₀, mem_univ _⟩) hsel
      (fun i hi heq => hnot i (mem_range.1 hi) heq.symm)
    exact (atMost_rowIdentities_of_netWeight_ne hu chunkOf s f t m hv).mono
      (fun β hβ => hβ.2) le_rfl

/-- The count for the compressed rows. -/
theorem atMost_badBeta {u n : ℕ} (hu : u < n) (chunkOf : ι → γ) {R : Rows K ι} (θ : K)
    (m : ℕ → K) (hbool : SelectorBoolean u R) (hchar : CountsInject K (u * Fintype.card ι)) :
    AtMost (badBeta u n chunkOf R θ m) (2 * (u * Fintype.card ι + u) - 1) :=
  -- the values version at the compressed values
  atMost_badBetaVals hu chunkOf _ _ m hbool hchar

/-- **Over `ZMod p` the characteristic hypothesis is not needed**: when it fails, the bound is
    larger than the field.

    * In words: over a prime field the count of `atMost_badBetaVals` holds with no condition on
      `p`.
    * Hypotheses: `p` prime; `hu`, `hbool` as in `atMost_badBetaVals`.
    * Does not say: that the bound is useful when it exceeds `p` (it is then trivial).
    * Proof: if `u * K < p`, `atMost_badBetaVals` with `CountsInject.of_lt`; otherwise
      `2 * (u * K + u) - 1 ≥ p = #(ZMod p)` and `atMost_of_card_le`. -/
theorem atMost_badBetaVals_zmod {p : ℕ} [Fact p.Prime] {u n : ℕ} (hu : u < n) (chunkOf : ι → γ)
    {s : ℕ → ZMod p} (f : ℕ → ι → ZMod p) (t m : ℕ → ZMod p)
    (hbool : ∀ i < u, s i = 0 ∨ s i = 1) :
    AtMost (badBetaVals u n chunkOf s f t m) (2 * (u * Fintype.card ι + u) - 1) := by
  -- if `u * K < p`, `atMost_badBetaVals` with `CountsInject.of_lt`; else
  -- `2 * (u * K + u) - 1 ≥ u * K ≥ p = Fintype.card (ZMod p)` and `atMost_of_card_le`
  by_cases hlt : u * Fintype.card ι < p
  · exact atMost_badBetaVals hu chunkOf f t m hbool (CountsInject.of_lt p hlt)
  · have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    refine atMost_of_card_le _ ?_
    rw [ZMod.card]
    have := (Fact.out : p.Prime).two_le
    omega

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
  rw [prod_eq_zero h₁ hz₁, mul_zero]
  symm
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : j = j₁
  · subst hj
    exact prod_eq_zero (mem_erase.2 ⟨hne.symm, h₂⟩) hz₂
  · exact prod_eq_zero (mem_erase.2 ⟨Ne.symm hj, h₁⟩) hz₁

/-- At a simple input pole (one vanishing factor) the helper identity holds for no `h`. -/
theorem helper_at_simple_pole {J : Type*} [DecidableEq J] (S : Finset J) (g : J → K) (h : K)
    {j₀ : J} (h₀ : j₀ ∈ S) (hz : g j₀ = 0) (hothers : ∀ j ∈ S, j ≠ j₀ → g j ≠ 0) :
    h * ∏ j ∈ S, g j ≠ ∑ j ∈ S, ∏ k ∈ S.erase j, g k := by
  -- left side zero; right side is the one term `∏_{k ≠ j₀} g k ≠ 0`, every other term keeping the
  -- vanishing factor `g j₀`
  rw [prod_eq_zero h₀ hz, mul_zero, sum_eq_single j₀]
  · exact (prod_ne_zero_iff.2 fun k hk =>
      hothers k (mem_of_mem_erase hk) (ne_of_mem_erase hk)).symm
  · intro j _ hj
    exact prod_eq_zero (mem_erase.2 ⟨Ne.symm hj, h₀⟩) hz
  · intro hn
    exact absurd h₀ hn

/-- The table pole is genuinely bad: over `ZMod 7`, one usable row looking up `3` in the table `1`,
    `m = 0`, `β = -1`: helper and accumulator columns exist. -/
example : ∃ (h : Fin 1 → ℕ → ZMod 7) (Z : ℕ → ZMod 7),
    RowIdentities 1 2 (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 1) (fun _ _ => 3) (fun _ => 1)
      (fun _ => 0) (-1) h Z := by
  -- `h = 1/2 = 4` on all rows, `Z = 0`; the accumulator row reads `m_0 = 0`
  have hc : ∀ c : Fin 1, chunkSet (fun _ : Fin 1 => (0 : Fin 1)) c = {0} := by decide
  refine ⟨fun _ _ => 4, fun _ => 0, rfl, rfl, fun c i _ => ?_, fun i _ => ?_⟩
  · rw [hc c]
    decide
  · simp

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
  -- as `atMost_badBetaVals`: a failure of the weighted relation is a value `v` outside the table
  -- with non-zero input weight, and the table weight there is an empty sum; then
  -- `atMost_rowIdentities_of_netWeight_ne`
  by_cases hsat : WeightedSatisfied u s f t
  · exact (atMost_empty _).mono (fun β hβ => hβ.1 hsat) le_rfl
  · simp only [WeightedSatisfied, not_forall] at hsat
    obtain ⟨v, hvt, hv⟩ := hsat
    have hne : ∑ q ∈ range u ×ˢ (univ : Finset ι) with f q.1 q.2 = v, s q.1
        ≠ ∑ i ∈ range u with t i = v, m i := by
      rw [filter_eq_empty_iff.2 fun i hi => hvt i (mem_range.1 hi), sum_empty]
      exact hv
    exact (atMost_rowIdentities_of_netWeight_ne hu chunkOf s f t m hne).mono
      (fun β hβ => hβ.2) le_rfl

/-- With a boolean selector and the characteristic bound, the weighted relation is the relation. -/
theorem valuesSatisfied_of_weighted {u : ℕ} {s : ℕ → K} {f : ℕ → ι → K} {t : ℕ → K}
    (hbool : ∀ i < u, s i = 0 ∨ s i = 1) (hchar : CountsInject K (u * Fintype.card ι))
    (hw : WeightedSatisfied u s f t) : ValuesSatisfied u s f t := by
  -- the weight at a selected out-of-table value is a positive count `≤ u * K`, non-zero
  -- (`netWeight_ne_of_not_mem_finset` against the zero multiplicities), while the weighted
  -- relation says it is zero
  intro i hi hsel j
  by_contra hnot
  simp only [not_exists, not_and] at hnot
  have hScard : #(range u ×ˢ (univ : Finset ι)) = u * Fintype.card ι := by
    rw [card_product, card_range, card_univ]
  have hv := netWeight_ne_of_not_mem_finset (range u ×ˢ (univ : Finset ι)) (range u)
    (s := fun q => s q.1) (f := fun q => f q.1 q.2) (t := t) (fun _ => 0)
    (fun q hq => hbool q.1 (mem_range.1 (mem_product.1 hq).1))
    (fun k hk hkL => hchar k hk (hScard ▸ hkL))
    (j₀ := (i, j)) (mem_product.2 ⟨mem_range.2 hi, mem_univ _⟩) hsel
    (fun i' hi' heq => hnot i' (mem_range.1 hi') heq.symm)
  rw [sum_const_zero] at hv
  exact hv (hw (f i j) fun i' hi' heq => hnot i' hi' heq.symm)

/-- **Booleanity cannot be dropped.** Over `ZMod 11`, selectors `1, -1` on two rows looking up
    `3` in the table `1` with `m = 0`: the relation fails and every `β` that is no pole is bad. -/
theorem selector_counterexample (β : ZMod 11) (h3 : β + 3 ≠ 0) (h1 : β + 1 ≠ 0) :
    ¬ ValuesSatisfied 2 (fun i => if i = 0 then 1 else -1) (fun _ (_ : Fin 1) => (3 : ZMod 11))
        (fun _ => 1) ∧
      ∃ (h : Fin 1 → ℕ → ZMod 11) (Z : ℕ → ZMod 11),
        RowIdentities 2 3 (fun _ : Fin 1 => (0 : Fin 1)) (fun i => if i = 0 then 1 else -1)
          (fun _ _ => 3) (fun _ => 1) (fun _ => 0) β h Z := by
  -- `h = 1/(3 + β)`, `Z = 0, 1/(3 + β), 0`: the two selected rows add `1/(3 + β)` and remove it
  have hc : ∀ c : Fin 1, chunkSet (fun _ : Fin 1 => (0 : Fin 1)) c = {0} := by decide
  have h3' : (3 : ZMod 11) + β ≠ 0 := by rwa [add_comm]
  refine ⟨?_, fun _ _ => (3 + β)⁻¹, fun i => if i = 1 then (3 + β)⁻¹ else 0,
    by simp, by simp, fun c i _ => ?_, fun i hi => ?_⟩
  · intro hv
    obtain ⟨i', _, he⟩ := hv 0 (by norm_num) (by simp) 0
    have he' : (3 : ZMod 11) = 1 := he
    exact absurd he' (by decide)
  · rw [hc c]
    simp [inv_mul_cancel₀ h3']
  · interval_cases i <;> simp

/-! ## 7. Satisfiability (the converse, non-vacuity) -/

/-- **Multiplicities exist, chosen before the challenge.** If every input of `S` with non-zero
    weight has its value among the table values `b i, i ∈ T`, some multiplicities `m` make
    `∑_{k ∈ S} c k / (a k + β) = ∑_{i ∈ T} m i / (b i + β)` hold for every `β` at once.

    * In words: each input sends its weight to one table row carrying its value; the table row adds
      up what it receives.
    * Hypotheses: `hsub`, the inclusion for the inputs of non-zero weight. No characteristic
      hypothesis, no booleanity.
    * Does not say: that `m` is the normalised multiplicity of the Rust prover (that one divides by
      the number of table rows carrying the value, and needs the characteristic bound); at a pole
      both sides use Lean's `0⁻¹ = 0` and the identity says nothing about the protocol.
    * Proof: induction on `S`; a new input of non-zero weight adds its weight to the multiplicity
      of a table row of the same value. Prototype `exists_multiplicities_sum`, with the table a
      `Finset` and the identity as functions of `β`. -/
theorem exists_multiplicities_sum {ι' κ : Type*} [DecidableEq ι'] [DecidableEq κ] (S : Finset ι')
    (c a : ι' → K) (T : Finset κ) (b : κ → K) (hsub : ∀ k ∈ S, c k ≠ 0 → ∃ i ∈ T, b i = a k) :
    ∃ m : κ → K, ∀ β : K, ∑ k ∈ S, c k * (a k + β)⁻¹ = ∑ i ∈ T, m i * (b i + β)⁻¹ := by
  -- induction on the inputs
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun β => by simp⟩
  | insert k₀ S hk₀ ih =>
    obtain ⟨m, hm⟩ := ih fun k hk => hsub k (mem_insert_of_mem hk)
    by_cases hc : c k₀ = 0
    · exact ⟨m, fun β => by rw [sum_insert hk₀, hm β, hc, zero_mul, zero_add]⟩
    · obtain ⟨i₀, hi₀, hb⟩ := hsub k₀ (mem_insert_self _ _) hc
      refine ⟨fun i => m i + if i = i₀ then c k₀ else 0, fun β => ?_⟩
      rw [sum_insert hk₀, hm β]
      simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', hi₀, if_true, hb]
      ring

/-- **The identities can be met when the relation holds**: some `m`, chosen before `β`, works for
    every `β` that is no pole of any row.

    * In words: an honest prover, whose selected inputs are all table values, can commit to
      multiplicities before `β` and then, for every `β` that makes no denominator vanish, fill
      in helper and accumulator columns that satisfy every row identity.
    * Hypotheses: `hbool`, `hsat`, used to send each selected input's `1` to a table row of the
      same value. `hu` and `hchar` are not used by the proof (the multiplicities are not the
      normalised ones, which would need `hchar`); the statement is frozen with them.
    * Does not say: anything at a pole; that `m` is the multiplicity the Rust prover computes.
    * Proof: `exists_multiplicities_sum` gives `m`; `h c i` is the sum of the inverses of chunk
      `c` (the helper identity, all `n` rows); `Z` is the running sum of the row terms (the
      accumulator identity by construction); `Z u = 0` is the identity of `m`. -/
theorem rowIdentities_exists {u n : ℕ} (hu : u < n) (chunkOf : ι → γ) {s : ℕ → K}
    {f : ℕ → ι → K} {t : ℕ → K} (hbool : ∀ i < u, s i = 0 ∨ s i = 1) (hchar : CountsInject K u)
    (hsat : ValuesSatisfied u s f t) :
    ∃ m : ℕ → K, ∀ β : K, (∀ i < n, ∀ j, f i j + β ≠ 0) → (∀ i < u, t i + β ≠ 0) →
      ∃ (h : γ → ℕ → K) (Z : ℕ → K), RowIdentities u n chunkOf s f t m β h Z := by
  -- `m` from `exists_multiplicities_sum` (each selected input sends its `1` to a table row of the
  -- same value; `hchar` is not needed); then for a `β` with no pole,
  -- `h c i = ∑_{j ∈ chunk c} 1/(f i j + β)` (the helper identity, all `n` rows),
  -- `Z i = ∑_{i' < i} (s i' * ∑_c h c i' - m i'/(t i' + β))` (the accumulator identity by
  -- construction); `Z u = 0` is the identity of `m`, after `sum_fiberwise` and `sum_product`
  obtain ⟨m, hm⟩ := exists_multiplicities_sum (range u ×ˢ (univ : Finset ι)) (fun q => s q.1)
    (fun q => f q.1 q.2) (range u) t (fun q hq hs0 => by
      have hi := mem_range.1 (mem_product.1 hq).1
      obtain ⟨i', hi', he⟩ := hsat q.1 hi ((hbool q.1 hi).resolve_left hs0) q.2
      exact ⟨i', mem_range.2 hi', he.symm⟩)
  refine ⟨m, fun β hf ht => ?_⟩
  have hrow : ∀ i, s i * ∑ c, ∑ j ∈ chunkSet chunkOf c, (f i j + β)⁻¹
      = ∑ j, s i * (f i j + β)⁻¹ := fun i => by
    simp only [chunkSet]
    rw [sum_fiberwise, mul_sum]
  refine ⟨fun c i => ∑ j ∈ chunkSet chunkOf c, (f i j + β)⁻¹,
    fun i => ∑ i' ∈ range i, (s i' * ∑ c, ∑ j ∈ chunkSet chunkOf c, (f i' j + β)⁻¹
      - m i' * (t i' + β)⁻¹), by simp, ?_, fun c i hi => ?_, fun i hi => ?_⟩
  · -- the return to zero: the identity of `m`
    have e := hm β
    rw [sum_product] at e
    simp only [sum_sub_distrib, hrow]
    rw [e, sub_self]
  · -- the helper identity, all factors non-zero (converse of `helper_eq_sum_inv`)
    rw [sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_prod_erase _ _ hj, ← mul_assoc, inv_mul_cancel₀ (hf i hi j), one_mul]
  · -- the accumulator identity: the running sum grows by the row term
    rw [sum_range_succ, add_sub_cancel_left, sub_sub_cancel_left, neg_mul, mul_assoc,
      inv_mul_cancel₀ (ht i hi), mul_one, neg_add_cancel]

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
