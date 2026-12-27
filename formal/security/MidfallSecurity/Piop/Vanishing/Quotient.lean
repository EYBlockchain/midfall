import Midfall.Reference.Exec.Linearization
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.Coprime.Lemmas
import MidfallSecurity.Piop.Vanishing.Trash

/-!
# Midfall.Security.Vanishing.Quotient: powers of `y`, the quotient at `x`, the linearisation

## What this file is
The combination of the flat list of identities by powers of `y` (identity `j` of `m` gets
`y^(m-1-j)`, `Exec/Linearization.lean:108-112`), the quotient check at `x` from the limbs
(`Verifier.lean:890-898`), the linearisation claim (`Linearization.lean:88-133`) and its
equivalence with the folded identity at `x`, and the deterministic core of the layer.

## What it is for
Chapter B, items 4 to 8.

## Where it sits
Imports `Trash`, the Reference `Exec/Linearization`, and Mathlib's `X_pow_sub_C_eq_prod`
(`FieldTheory/KummerExtension`) and `Finset.prod_dvd_of_coprime` (`RingTheory/Coprime/Lemmas`).
Used by the assembly (layer F).

## Main declarations
`combine`, `badY`, `atMost_badY`, `zeroOnRows_combine`, `revFold_map_eq_sum`, `revFold_eq_sum`,
`recombine`, `QuotientCheck`, `eval_recombine`, `badX`, `atMost_badX`, `zeroOnRows_iff_dvd`,
`natDegree_residual_le`, `quotientCheck_of_eq`, `linearization_iff_of_eq`, `linearization_iff`,
`noneSum` and the lemmas of the grouped fold, `computeLinearizationCommitment_ok`,
`identities_vanish_of_check`, `vanishing_layer_sound`.

## How to read it
Every proof is complete (2026-12-27); each is preceded by its strategy. `zeroOnRows_iff_dvd` is the
prototype `security-prototypes/counting-core/RootCount.lean`
(`forall_eval_pow_eq_zero_iff_X_pow_sub_one_dvd`), copied.

## What it does not do
The opening argument (layer E) that turns acceptance into the linearisation claim; the permutation
and lookup identities themselves (layers C, D), which enter as lists of polynomials.
-/

set_option autoImplicit false

namespace Midfall.Security.Vanishing

open Midfall.Halo2 Polynomial

variable {F : Type} [Field F]

/-! ## Powers of `y` -/

/-- The combination of a flat list of identities: entry `j` of `m` gets `y ^ (m - 1 - j)`. -/
noncomputable def combine (I : List F[X]) (y : F) : F[X] :=
  ∑ j : Fin I.length, C (y ^ (I.length - 1 - j.val)) * I.get j

/-- Bad `y`: the combination vanishes on the rows although some identity does not. -/
def badY (ω : F) (n : ℕ) (I : List F[X]) : Set F :=
  {y | ZeroOnRows ω n (combine I y) ∧ ¬ ∀ P ∈ I, ZeroOnRows ω n P}

/-- **In words:** at most `m - 1` values of `y` hide a non-vanishing identity. Error `m - 1`.
    **Proof:** at a row where some `I_j` is non-zero, a bad `y` is a root of the non-zero
    polynomial `Σ_j I_j(a) · Y^(m-1-j)`; `atMost_sum_mul_pow` after `Fin.revPerm`. -/
theorem atMost_badY (ω : F) (n : ℕ) (I : List F[X]) : AtMost (badY ω n I) (I.length - 1) := by
  -- 1. If every identity vanishes, the set is empty. 2. Otherwise fix a row `ω ^ i` and an entry
  -- `I_j` non-zero there (they do not depend on `y`). 3. A bad `y` makes the combination vanish
  -- at `ω ^ i`, i.e. is a root of `Σ_j I_j(ω^i) Y^(m-1-j)` (`atMost_sum_mul_pow_rev`).
  by_cases hall : ∀ P ∈ I, ZeroOnRows ω n P
  · exact (atMost_empty _).mono (fun y hy => hy.2 hall) (Nat.zero_le _)
  · simp only [ZeroOnRows, not_forall, exists_prop] at hall
    obtain ⟨P, hP, i, hi, hne⟩ := hall
    obtain ⟨j, rfl⟩ := List.get_of_mem hP
    -- The values of the identities at the row: not all zero.
    let a : Fin I.length → F := fun j => (I.get j).eval (ω ^ i)
    have ha : a ≠ 0 := fun h0 => hne (by simpa [a] using congrFun h0 j)
    refine (atMost_sum_mul_pow_rev ha).mono ?_ le_rfl
    rintro y ⟨hy, -⟩
    have h := hy i hi
    simp only [combine, eval_finsetSum, eval_mul, eval_C] at h
    exact Eq.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _) h

/-- **In words (converse):** if every identity vanishes on the rows, so does the combination. -/
theorem zeroOnRows_combine (ω : F) (n : ℕ) (I : List F[X]) (h : ∀ P ∈ I, ZeroOnRows ω n P)
    (y : F) : ZeroOnRows ω n (combine I y) := by
  -- `eval_finsetSum`, `eval_mul`, `Finset.sum_eq_zero`, `List.get_mem`.
  intro i hi
  simp only [combine, eval_finsetSum, eval_mul, eval_C]
  exact Finset.sum_eq_zero fun j _ => by rw [h _ (List.get_mem I j) i hi, mul_zero]

/-- **The reverse walk of mapped values.**
    * In words: walking a list from its end with a running power starting at `1`, adding
      `power · v a` at each element `a` and multiplying the power by `y`, computes
      `Σ_j y^(m-1-j) · v (l_j)` (first component) and `y ^ m` (second component).
    * Hypotheses: none.
    * Does not say: anything about the grouping by selector (`noneSum_foldl_groupedAdd`).
    * Proof: below. Used by `revFold_eq_sum` (`v = id`) and `computeLinearizationCommitment_ok`. -/
theorem revFold_map_eq_sum {α : Type} (y : F) (v : α → F) (l : List α) :
    l.reverse.foldl (fun (st : F × F) a => (st.1 + st.2 * v a, st.2 * y)) (0, 1)
      = (∑ j : Fin l.length, y ^ (l.length - 1 - j.val) * v (l.get j), y ^ l.length) := by
  -- Induction on `l` (`List.reverse_cons`, `List.foldl_append`: the head is folded last), with
  -- the running power in the statement (`y ^ |l|`); the new head gets `y ^ |tail|`
  -- (`Fin.sum_univ_succ`).
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.reverse_cons, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    change _ = (∑ j : Fin (xs.length + 1), y ^ (xs.length + 1 - 1 - j.val) * v ((x :: xs).get j),
      y ^ (xs.length + 1))
    rw [Fin.sum_univ_succ]
    have hs : ∑ j : Fin xs.length,
          y ^ (xs.length + 1 - 1 - (Fin.succ j).val) * v ((x :: xs).get (Fin.succ j))
        = ∑ j : Fin xs.length, y ^ (xs.length - 1 - j.val) * v (xs.get j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, show xs.length + 1 - 1 - (j.val + 1) = xs.length - 1 - j.val by omega]
      rfl
    rw [hs]
    have h0 : (x :: xs).get 0 = x := rfl
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, h0]
    refine Prod.ext ?_ ?_
    · dsimp only
      ring
    · dsimp only
      ring

/-- **In words:** the verifier's reverse walk with a running power starting at `1`
    (`Linearization.lean:108-112`, ungrouped) computes `Σ_j y^(m-1-j) · e_j`. -/
theorem revFold_eq_sum (y : F) (e : List F) :
    (e.reverse.foldl (fun (st : F × F) v => (st.1 + st.2 * v, st.2 * y)) (0, 1)).1
      = ∑ j : Fin e.length, y ^ (e.length - 1 - j.val) * e.get j := by
  -- The first component of `revFold_map_eq_sum` with `v = id`.
  exact congrArg Prod.fst (revFold_map_eq_sum y id e)

/-! ## The quotient at `x` -/

/-- The quotient from its limbs: limb `i` is shifted by `X ^ (i * (n - 1))`. -/
noncomputable def recombine (n : ℕ) {ℓ : ℕ} (h : Fin ℓ → F[X]) : F[X] :=
  ∑ i : Fin ℓ, X ^ (i.val * (n - 1)) * h i

/-- The check at `x`, as the linearisation makes it once the commitments are opened. -/
def QuotientCheck (n : ℕ) {ℓ : ℕ} (N : F[X]) (h : Fin ℓ → F[X]) (x : F) : Prop :=
  N.eval x = (x ^ n - 1) * ∑ i : Fin ℓ, (x ^ (n - 1)) ^ i.val * (h i).eval x

/-- **The recombined quotient at a point.**
    * In words: the value at `x` of the quotient recombined from its limbs is
      `Σ_i (x ^ (n-1)) ^ i · h_i(x)`, the right-hand side of `QuotientCheck`.
    * Hypotheses: none.
    * Does not say: anything about the limbs' degrees.
    * Proof: `eval_finsetSum`, `eval_mul`, `eval_pow`, `eval_X`, and `x ^ (i(n-1)) =
      (x ^ (n-1)) ^ i` (`pow_mul`). Used by `quotientCheck_of_eq` and `atMost_badX`. -/
theorem eval_recombine (n : ℕ) {ℓ : ℕ} (h : Fin ℓ → F[X]) (x : F) :
    (recombine n h).eval x = ∑ i : Fin ℓ, (x ^ (n - 1)) ^ i.val * (h i).eval x := by
  -- Evaluate term by term, then regroup the power.
  simp only [recombine, eval_finsetSum, eval_mul, eval_pow, eval_X]
  exact Finset.sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm (n - 1)]

/-- **In words:** vanishing on the `n` rows is divisibility by `X ^ n - 1`. -/
theorem zeroOnRows_iff_dvd {ω : F} {n : ℕ} (hω : IsPrimitiveRoot ω n) (hn : 0 < n) (f : F[X]) :
    ZeroOnRows ω n f ↔ (X ^ n - 1 : F[X]) ∣ f := by
  -- Proved in `security-prototypes/counting-core/RootCount.lean`
  -- (`forall_eval_pow_eq_zero_iff_X_pow_sub_one_dvd`): `X_pow_sub_C_eq_prod`, `Finset.prod_dvd_of_coprime`.
  -- 1. `X ^ n - 1 = Π_{i<n} (X - ω ^ i)` (`ω` primitive). 2. `→`: the factors are pairwise
  -- coprime (the `ω ^ i` are distinct, `pow_inj`) and each divides `f` (a root), so their product
  -- does. 3. `←`: `(ω ^ i) ^ n = 1`, so `X ^ n - 1` vanishes at each row.
  have hprod : (X ^ n - 1 : F[X]) = ∏ i ∈ Finset.range n, (X - C (ω ^ i)) := by
    have h := X_pow_sub_C_eq_prod hω hn (one_pow n : (1 : F) ^ n = 1)
    simpa using h
  constructor
  · intro h
    rw [hprod]
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      rw [isUnit_iff_ne_zero, sub_ne_zero]
      intro heq
      exact hij (hω.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) heq)
    · intro i hi
      exact Polynomial.dvd_iff_isRoot.2 (h i (Finset.mem_range.1 hi))
  · rintro ⟨Q, rfl⟩ i _
    have h1 : (ω ^ i) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    simp [h1]

/-- Bad `x`: in the domain (where `lIRange` is wrong, H3), or the check passes although the
    combination does not vanish on the rows. A function of `N` and the limbs (fixed before `x`). -/
def badX (ω : F) (n : ℕ) {ℓ : ℕ} (N : F[X]) (h : Fin ℓ → F[X]) : Set F :=
  {x | x ^ n = 1 ∨ (QuotientCheck n N h x ∧ ¬ ZeroOnRows ω n N)}

/-- **In words:** at most `n + Δ` bad `x`, with `Δ` a degree bound of the residual
    `N - (X^n - 1) · recombine h`. Error `n + Δ`. **Hypotheses:** `hω`, `hn` (the domain);
    `hΔ` (dropped: no bound). **Proof:** `X^n - 1` has `n` roots (`atMost_roots`); the residual
    is non-zero when `N` does not vanish (`zeroOnRows_iff_dvd`), and the check is its root
    (`atMost_roots_of_natDegree_le`); `AtMost.union`. -/
theorem atMost_badX {ω : F} {n : ℕ} (hω : IsPrimitiveRoot ω n) (hn : 0 < n) {ℓ Δ : ℕ}
    (N : F[X]) (h : Fin ℓ → F[X]) (hΔ : (N - (X ^ n - 1) * recombine n h).natDegree ≤ Δ) :
    AtMost (badX ω n N h) (n + Δ) := by
  -- 1. Split `badX` into the roots of `X ^ n - 1` and the roots of the residual
  -- `R = N - (X^n - 1) · recombine h` (the check at `x` is `R(x) = 0`, `eval_recombine`).
  -- 2. `X ^ n - 1 ≠ 0` has degree `n`. 3. If `N` vanishes on the rows the second part is empty;
  -- otherwise `R ≠ 0` (else `X ^ n - 1 ∣ N`, `zeroOnRows_iff_dvd`) and `deg R ≤ Δ` (`hΔ`).
  -- Step 1.
  have hsplit : badX ω n N h ⊆ {x | (X ^ n - 1 : F[X]).eval x = 0} ∪
      {x | (N - (X ^ n - 1) * recombine n h).eval x = 0 ∧ ¬ ZeroOnRows ω n N} := by
    rintro x (hx | ⟨hc, hz⟩)
    · left
      simp [hx]
    · right
      refine ⟨?_, hz⟩
      unfold QuotientCheck at hc
      simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_recombine]
      rw [hc, sub_self]
  refine AtMost.mono (AtMost.union ?_ ?_) hsplit le_rfl
  · -- Step 2.
    have hne : (X ^ n - 1 : F[X]) ≠ 0 := by simpa using X_pow_sub_C_ne_zero hn (1 : F)
    exact atMost_roots_of_natDegree_le hne ((natDegree_sub_le _ _).trans (by simp))
  · -- Step 3.
    by_cases hz : ZeroOnRows ω n N
    · exact (atMost_empty _).mono (fun x hx => hx.2 hz) (Nat.zero_le _)
    · have hR : N - (X ^ n - 1) * recombine n h ≠ 0 := by
        intro h0
        apply hz
        rw [zeroOnRows_iff_dvd hω hn]
        exact ⟨recombine n h, sub_eq_zero.1 h0⟩
      exact (atMost_roots_of_natDegree_le hR hΔ).mono (fun x hx => hx.1) le_rfl

/-- **In words:** the residual's degree in terms of the setup: `N` of degree `≤ Δ`, limbs of
    degree `≤ D` (`D < N_srs`), and `n + (ℓ - 1)(n - 1) + D ≤ Δ`. -/
theorem natDegree_residual_le {n ℓ D Δ : ℕ} (N : F[X]) (h : Fin ℓ → F[X])
    (hN : N.natDegree ≤ Δ) (hh : ∀ i, (h i).natDegree ≤ D)
    (hΔ : n + (ℓ - 1) * (n - 1) + D ≤ Δ) :
    (N - (X ^ n - 1) * recombine n h).natDegree ≤ Δ := by
  -- `natDegree_sub_le`, `natDegree_mul_le`, `natDegree_X_pow_sub_C`, `natDegree_sum_le_of_forall_le`.
  -- `deg (X^n - 1) ≤ n`; limb `i` is shifted by `X ^ (i(n-1))` with `i ≤ ℓ - 1`, so
  -- `deg (recombine h) ≤ (ℓ-1)(n-1) + D`; the product is `≤ n + (ℓ-1)(n-1) + D ≤ Δ`.
  refine (natDegree_sub_le _ _).trans (max_le hN ?_)
  refine natDegree_mul_le.trans ?_
  have h1 : (X ^ n - 1 : F[X]).natDegree ≤ n := (natDegree_sub_le _ _).trans (by simp)
  have h2 : (recombine n h).natDegree ≤ (ℓ - 1) * (n - 1) + D := by
    unfold recombine
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine natDegree_mul_le.trans (Nat.add_le_add ?_ (hh i))
    rw [natDegree_X_pow]
    exact Nat.mul_le_mul_right _ (by omega : i.val ≤ ℓ - 1)
  calc _ ≤ n + ((ℓ - 1) * (n - 1) + D) := Nat.add_le_add h1 h2
    _ = n + (ℓ - 1) * (n - 1) + D := (Nat.add_assoc _ _ _).symm
    _ ≤ Δ := hΔ

/-- **In words (converse):** if the limbs recombine to the quotient, the check holds at every `x`. -/
theorem quotientCheck_of_eq {n ℓ : ℕ} (N : F[X]) (h : Fin ℓ → F[X])
    (hq : N = (X ^ n - 1) * recombine n h) (x : F) : QuotientCheck n N h x := by
  -- `congrArg (eval x)`, `eval_mul`, `eval_sub`, `eval_finsetSum`, `pow_mul` (`eval_recombine`).
  unfold QuotientCheck
  rw [hq, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_recombine]

/-! ## The linearisation -/

/-- **Lemma L with the folded entry named.**
    * In words: `linearization_iff` for any function `M` that agrees with the statement's folded
      entry (`qs s * e j` on an entry tagged `s`, `e j` on an untagged one). Stated with `M` so the
      proof never restates the `match` of `linearization_iff`.
    * Hypotheses: `htag`, every tag is in `sels`; `hMs`, `hMn`, what `M` is.
    * Does not say: anything about the opening (layer E).
    * Proof: split `Σ_j y^(m-1-j) M j` into untagged and tagged entries
      (`Finset.sum_filter_add_sum_filter_not`); the tagged part, entry by entry, is the sum over
      `sels` of the per-selector sums (`Finset.sum_comm`, `Finset.sum_ite_eq`, `htag`); factor
      `1 - x ^ n` out of the limbs (`Finset.mul_sum`); both sides are then the same linear
      equation (`linear_combination`). Used by `linearization_iff`. -/
theorem linearization_iff_of_eq {m ℓ : ℕ} (n : ℕ) (x y : F) (e M : Fin m → F)
    (tag : Fin m → Option ℕ) (sels : Finset ℕ) (htag : ∀ j s, tag j = some s → s ∈ sels)
    (qs : ℕ → F) (hx : Fin ℓ → F) (hMs : ∀ j s, tag j = some s → M j = qs s * e j)
    (hMn : ∀ j, tag j = none → M j = e j) :
    (∑ i : Fin ℓ, (1 - x ^ n) * (x ^ (n - 1)) ^ i.val * hx i)
        + ∑ s ∈ sels, (∑ j ∈ Finset.univ.filter (fun j => tag j = some s),
              y ^ (m - 1 - j.val) * e j) * qs s
      = - ∑ j ∈ Finset.univ.filter (fun j => tag j = none), y ^ (m - 1 - j.val) * e j
    ↔
    ∑ j : Fin m, y ^ (m - 1 - j.val) * M j
      = (x ^ n - 1) * ∑ i : Fin ℓ, (x ^ (n - 1)) ^ i.val * hx i := by
  -- 1. Factor `1 - x ^ n` out of the limbs. 2. Split the folded sum into untagged and tagged
  -- entries; the tagged part is the per-selector sum. 3. `linear_combination` both ways.
  -- Step 1.
  have hH : ∑ i : Fin ℓ, (1 - x ^ n) * (x ^ (n - 1)) ^ i.val * hx i
      = (1 - x ^ n) * ∑ i : Fin ℓ, (x ^ (n - 1)) ^ i.val * hx i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  -- Step 2.
  have hsplit : ∑ j : Fin m, y ^ (m - 1 - j.val) * M j
      = ∑ j ∈ Finset.univ.filter (fun j => tag j = none), y ^ (m - 1 - j.val) * e j
        + ∑ s ∈ sels, (∑ j ∈ Finset.univ.filter (fun j => tag j = some s),
            y ^ (m - 1 - j.val) * e j) * qs s := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => tag j = none)]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by rw [hMn j (Finset.mem_filter.1 hj).2]
    · simp_rw [Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases hj : tag j with
      | none => simp
      | some s0 =>
        rw [hMs j s0 hj]
        simp only [reduceCtorEq, not_false_eq_true, ite_true, Option.some.injEq,
          Finset.sum_ite_eq, htag j s0 hj]
        ring
  -- Step 3.
  rw [hH, hsplit]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- **In words (Lemma L):** "the linear commitment `Σ (1 - x^n)(x^(n-1))^i [h_i] + Σ_s c_s [q_s]`
    opens at `x` to `-Σ_{untagged} y^… e_j`" is the folded identity at `x`, the tagged entries
    multiplied by their selector's value. Error 0. -/
theorem linearization_iff {m ℓ : ℕ} (n : ℕ) (x y : F) (e : Fin m → F) (tag : Fin m → Option ℕ)
    (sels : Finset ℕ) (htag : ∀ j s, tag j = some s → s ∈ sels) (qs : ℕ → F) (hx : Fin ℓ → F) :
    (∑ i : Fin ℓ, (1 - x ^ n) * (x ^ (n - 1)) ^ i.val * hx i)
        + ∑ s ∈ sels, (∑ j ∈ Finset.univ.filter (fun j => tag j = some s),
              y ^ (m - 1 - j.val) * e j) * qs s
      = - ∑ j ∈ Finset.univ.filter (fun j => tag j = none), y ^ (m - 1 - j.val) * e j
    ↔
    ∑ j : Fin m, y ^ (m - 1 - j.val) * (match tag j with | some s => qs s * e j | none => e j)
      = (x ^ n - 1) * ∑ i : Fin ℓ, (x ^ (n - 1)) ^ i.val * hx i := by
  -- `Finset.sum_filter_add_sum_filter_not` on `tag j = none`; the tagged part regrouped by
  -- selector; `Finset.mul_sum`; `linear_combination`: all in `linearization_iff_of_eq`, applied
  -- to the folded entry of the statement.
  exact linearization_iff_of_eq n x y e _ tag sels htag qs hx (fun j s h => by simp only [h])
    (fun j h => by simp only [h])

/-! ### The grouped fold of the linearisation (`computeLinearizationCommitment`) -/

/-- The sum of the values of the untagged entries (key `none`) of an association list: what the
    verifier subtracts from the expected evaluation (`Linearization.lean:118-123`). Used by
    `computeLinearizationCommitment_ok`. -/
def noneSum (l : List (Option ℕ × F)) : F := (l.map fun p => if p.1 = none then p.2 else 0).sum

/-- **`noneSum` of a cons.** In words: the head contributes its value if untagged. Proof: the
    definition (`List.map_cons`, `List.sum_cons`). Used by the lemmas below. -/
theorem noneSum_cons (p : Option ℕ × F) (l : List (Option ℕ × F)) :
    noneSum (p :: l) = (if p.1 = none then p.2 else 0) + noneSum l := by
  -- Unfold the map and the sum.
  simp [noneSum]

/-- **Grouping adds to the untagged sum exactly the untagged value.**
    * In words: inserting `(key, v)` with `groupedAdd` adds `v` to `noneSum` if `key = none`, and
      nothing otherwise (a tagged value lands in a tagged bucket).
    * Hypotheses: none.
    * Does not say: where the entry lands.
    * Proof: induction on the list, following `groupedAdd.go`'s three cases. -/
theorem noneSum_groupedAdd (acc : List (Option ℕ × F)) (key : Option ℕ) (v : F) :
    noneSum (groupedAdd acc key v) = noneSum acc + if key = none then v else 0 := by
  -- Induction on `acc`: the matching bucket gets `v`; a new bucket holds `v`; or recurse.
  unfold groupedAdd
  induction acc with
  | nil => simp [groupedAdd.go, noneSum]
  | cons a rest ih =>
    obtain ⟨k, e⟩ := a
    by_cases h1 : (k == key) = true
    · have hk : k = key := by simpa using h1
      subst hk
      simp only [groupedAdd.go, if_pos h1, noneSum_cons]
      by_cases hn : k = none <;> simp [hn] <;> ring
    · by_cases h2 : optionNatLt key k = true
      · simp only [groupedAdd.go, if_neg h1, if_pos h2, noneSum_cons]
        ring
      · simp only [groupedAdd.go, if_neg h1, if_neg h2, noneSum_cons, ih]
        ring

/-- **The keys of a grouped list come from the old list or the new key.**
    * In words: every entry of `groupedAdd acc key v` has key `key` or a key of `acc`.
    * Hypotheses: none.
    * Does not say: that the keys stay sorted.
    * Proof: induction on the list, following `groupedAdd.go`. -/
theorem key_mem_groupedAdd (acc : List (Option ℕ × F)) (key : Option ℕ) (v : F) :
    ∀ p ∈ groupedAdd acc key v, p.1 = key ∨ ∃ q ∈ acc, q.1 = p.1 := by
  -- Induction on `acc`, case by case of `groupedAdd.go`.
  unfold groupedAdd
  induction acc with
  | nil => simp [groupedAdd.go]
  | cons a rest ih =>
    obtain ⟨k, e⟩ := a
    intro p hp
    simp only [groupedAdd.go] at hp
    split_ifs at hp with h1 h2
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact Or.inr ⟨(k, e), by simp, rfl⟩
      · exact Or.inr ⟨p, by simp [hp], rfl⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact Or.inl rfl
      · exact Or.inr ⟨p, by simpa using hp, rfl⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact Or.inr ⟨(k, e), by simp, rfl⟩
      · rcases ih p hp with h | ⟨q, hq, hqp⟩
        · exact Or.inl h
        · exact Or.inr ⟨q, by simp [hq], hqp⟩

/-- **A property of the keys survives the grouped fold.**
    * In words: if every key of the start list and of the entries has property `P`, every key of
      the result of the verifier's grouped fold (`Linearization.lean:108-112`) has it.
    * Hypotheses: `hl`, `hst`, the keys of the entries and of the start list.
    * Does not say: anything about the values.
    * Proof: induction on the entries, the state generalised; `key_mem_groupedAdd`. -/
theorem keys_foldl_groupedAdd (P : Option ℕ → Prop) (y : F) (l : List (Option ℕ × F))
    (hl : ∀ e ∈ l, P e.1) (st : List (Option ℕ × F) × F) (hst : ∀ p ∈ st.1, P p.1) :
    ∀ p ∈ (l.foldl (fun st e => (groupedAdd st.1 e.1 (st.2 * e.2), st.2 * y)) st).1, P p.1 := by
  -- Induction on `l`; one step keeps the property by `key_mem_groupedAdd`.
  induction l generalizing st with
  | nil => exact hst
  | cons e l ih =>
    simp only [List.foldl_cons]
    refine ih (fun e' he' => hl e' (by simp [he'])) _ ?_
    intro p hp
    rcases key_mem_groupedAdd _ _ _ p hp with h | ⟨q, hq, hqp⟩
    · rw [h]
      exact hl e (by simp)
    · rw [← hqp]
      exact hst q hq

/-- **The untagged sum of the grouped fold is the ungrouped walk of the untagged values.**
    * In words: projecting the verifier's grouped fold to (`noneSum` of the buckets, running
      power) gives the plain reverse walk that adds `power · e.2` for an untagged entry and
      nothing for a tagged one.
    * Hypotheses: none.
    * Does not say: anything about the tagged buckets.
    * Proof: induction on the entries, the state generalised; `noneSum_groupedAdd`, `mul_ite`. -/
theorem noneSum_foldl_groupedAdd (y : F) (l : List (Option ℕ × F))
    (st : List (Option ℕ × F) × F) :
    (noneSum (l.foldl (fun st e => (groupedAdd st.1 e.1 (st.2 * e.2), st.2 * y)) st).1,
      (l.foldl (fun st e => (groupedAdd st.1 e.1 (st.2 * e.2), st.2 * y)) st).2)
      = l.foldl (fun (st : F × F) e => (st.1 + st.2 * (if e.1 = none then e.2 else 0), st.2 * y))
          (noneSum st.1, st.2) := by
  -- Induction on `l`; one step is `noneSum_groupedAdd`.
  induction l generalizing st with
  | nil => rfl
  | cons e l ih =>
    simp only [List.foldl_cons]
    rw [ih, noneSum_groupedAdd, mul_ite, mul_zero]

/-- **The limb scalars of the linearisation: one per limb.**
    * In words: the verifier's fold over `range ℓ` appending the running scalar produces a list
      of length `ℓ` more than it started with.
    * Hypotheses: none.
    * Does not say: the values (`(1 - x^n) · sf ^ i`).
    * Proof: induction on the list, the state generalised. -/
theorem length_foldl_limbScalars (sf : F) (l : List ℕ) (a : List F) (c : F) :
    (l.foldl (fun (acc : List F × F) _ => (acc.1 ++ [acc.2], acc.2 * sf)) (a, c)).1.length
      = a.length + l.length := by
  -- Induction on `l`: each step appends one scalar.
  induction l generalizing a c with
  | nil => simp
  | cons _ l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- **The emission fold succeeds and keeps the three lists in step.**
    * In words: for a `step` that appends one point, one scalar and one label for an entry tagged
      with an in-range column and subtracts the value of an untagged entry, the `Except` fold over
      a list whose tags are in range succeeds; the three lists grow by the same number `k`; and the
      expected evaluation drops by `noneSum`.
    * Hypotheses: `hsome`, `hnone`, what `step` does; `hL`, the tags are below `size`.
    * Does not say: which points are appended.
    * Proof: induction on the list, the state generalised. Used by `foldlM_newLinear_ok`. -/
theorem foldlM_step_ok {G₁ : Type} (size : ℕ)
    (step : List G₁ × List F × List CommitmentLabel × F → Option ℕ × F →
      Except Fault (List G₁ × List F × List CommitmentLabel × F))
    (hsome : ∀ st c e, c < size → ∃ com lab,
      step st (some c, e) = .ok (st.1 ++ [com], st.2.1 ++ [e], st.2.2.1 ++ [lab], st.2.2.2))
    (hnone : ∀ st e, step st (none, e) = .ok (st.1, st.2.1, st.2.2.1, st.2.2.2 - e))
    (L : List (Option ℕ × F)) (hL : ∀ p ∈ L, ∀ c, p.1 = some c → c < size)
    (st : List G₁ × List F × List CommitmentLabel × F) :
    ∃ (st' : List G₁ × List F × List CommitmentLabel × F) (k : ℕ),
      L.foldlM step st = .ok st' ∧ st'.1.length = st.1.length + k ∧
      st'.2.1.length = st.2.1.length + k ∧ st'.2.2.1.length = st.2.2.1.length + k ∧
      st'.2.2.2 = st.2.2.2 - noneSum L := by
  -- Induction on `L`, generalising the state; an untagged entry changes only the evaluation, a
  -- tagged one appends to the three lists.
  induction L generalizing st with
  | nil => exact ⟨st, 0, rfl, rfl, rfl, rfl, by simp [noneSum]⟩
  | cons a L ih =>
    obtain ⟨key, e⟩ := a
    have hL' : ∀ p ∈ L, ∀ c, p.1 = some c → c < size := fun p hp => hL p (by simp [hp])
    cases key with
    | none =>
      obtain ⟨st', k, h, h1, h2, h3, h4⟩ := ih hL' (st.1, st.2.1, st.2.2.1, st.2.2.2 - e)
      refine ⟨st', k, ?_, h1, h2, h3, ?_⟩
      · rw [List.foldlM_cons, hnone]
        exact h
      · rw [h4]
        simp only [noneSum, List.map_cons, List.sum_cons, if_true]
        ring
    | some c =>
      obtain ⟨com, lab, hs⟩ := hsome st c e (hL (some c, e) (by simp) c rfl)
      obtain ⟨st', k, h, h1, h2, h3, h4⟩ :=
        ih hL' (st.1 ++ [com], st.2.1 ++ [e], st.2.2.1 ++ [lab], st.2.2.2)
      refine ⟨st', k + 1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.foldlM_cons, hs]
        exact h
      · rw [h1]
        simp only [List.length_append, List.length_singleton]
        omega
      · rw [h2]
        simp only [List.length_append, List.length_singleton]
        omega
      · rw [h3]
        simp only [List.length_append, List.length_singleton]
        omega
      · rw [h4]
        simp [noneSum]

/-- **The linearisation query is built with no fault.**
    * In words: the emission fold of `foldlM_step_ok` followed by `VerifierQuery.newLinear`
      succeeds, at the point `x`, with the expected evaluation `st.2.2.2 - noneSum L` (named
      `target`, so that this lemma applies to the verifier's code as it stands).
    * Hypotheses: as `foldlM_step_ok`; `hl1`, `hl2`, the three start lists have one length;
      `ht`, the target.
    * Does not say: the commitment's group value (layer E).
    * Proof: `foldlM_step_ok`; the lengths agree, so `newLinear`'s two assertions pass. -/
theorem foldlM_newLinear_ok {G₁ : Type} (size : ℕ)
    (step : List G₁ × List F × List CommitmentLabel × F → Option ℕ × F →
      Except Fault (List G₁ × List F × List CommitmentLabel × F))
    (hsome : ∀ st c e, c < size → ∃ com lab,
      step st (some c, e) = .ok (st.1 ++ [com], st.2.1 ++ [e], st.2.2.1 ++ [lab], st.2.2.2))
    (hnone : ∀ st e, step st (none, e) = .ok (st.1, st.2.1, st.2.2.1, st.2.2.2 - e))
    (L : List (Option ℕ × F)) (hL : ∀ p ∈ L, ∀ c, p.1 = some c → c < size)
    (st : List G₁ × List F × List CommitmentLabel × F) (hl1 : st.1.length = st.2.1.length)
    (hl2 : st.1.length = st.2.2.1.length) (x : F) (lbl : CommitmentLabel) (target : F)
    (ht : st.2.2.2 - noneSum L = target) :
    ∃ q, (do
        let r ← L.foldlM step st
        VerifierQuery.newLinear x lbl r.1.toArray r.2.1.toArray r.2.2.1.toArray r.2.2.2)
        = Except.ok q ∧ q.point = x ∧ q.eval = target := by
  -- The fold succeeds (`foldlM_step_ok`) with lists of one length; `newLinear` then returns.
  obtain ⟨st', k, h, h1, h2, h3, h4⟩ := foldlM_step_ok size step hsome hnone L hL st
  have hA : st'.1.length = st'.2.1.length := by omega
  have hB : st'.1.length = st'.2.2.1.length := by omega
  have hC : st'.2.1.length = st'.2.2.1.length := by omega
  refine ⟨VerifierQuery.mk x lbl (.linear st'.1.toArray st'.2.1.toArray st'.2.2.1.toArray)
    st'.2.2.2, ?_, rfl, ?_⟩
  · rw [h]
    simp [VerifierQuery.newLinear, hA, hC, bind, Except.bind, pure, Except.pure]
  · show st'.2.2.2 = target
    rw [h4, ht]

/-- **In words:** with every tag in range, the Reference builds the linearisation query with no
    fault, at the point `x`, with value `-Σ_{untagged} y^(m-1-j)·e_j`. (`= .ok _`: not vacuous.)
    The commitment's group value is layer E's (`CommitmentReference.linear`). -/
theorem computeLinearizationCommitment_ok {G₁ : Type} [BEq F] (vk : VerifyingKey F G₁)
    (es : Array (Option ℕ × F)) (x y xn sf : F) (limbs : Array G₁)
    (hrange : ∀ e ∈ es, ∀ c, e.1 = some c → c < vk.fixedCommitments.size) :
    ∃ q, computeLinearizationCommitment es vk x y xn sf limbs = .ok q ∧ q.point = x ∧
      q.eval = - ∑ j : Fin es.size,
        (if es[j].1 = none then y ^ (es.size - 1 - j.val) * es[j].2 else 0) := by
  -- The up-front check passes (`hrange`); `groupedAdd` keeps per-key sums (list induction);
  -- the `none` bucket is subtracted once (`step`); `revFold_eq_sum`; `newLinear` lengths agree.
  -- 1. The up-front range check cannot fail under `hrange`.
  -- 2. `foldlM_newLinear_ok` on the emission fold: the step's two cases; the tags of the grouped
  --    list are in range (`keys_foldl_groupedAdd`); the start lists have length `|limbs|`
  --    (`length_foldl_limbScalars`).
  -- 3. The target: `noneSum` of the grouped list is the walk of the untagged values
  --    (`noneSum_foldl_groupedAdd`), i.e. the sum with descending powers (`revFold_map_eq_sum`).
  unfold computeLinearizationCommitment
  split
  · -- Step 1.
    rename_i hbad
    exfalso
    obtain ⟨e, he, hm⟩ := List.any_eq_true.1 hbad
    rcases e with ⟨_ | c, v⟩
    · simp at hm
    · simp only [decide_eq_true_eq] at hm
      exact absurd (hrange (some c, v) (by simpa using he) c rfl) (not_lt.2 hm)
  · -- Step 2.
    refine foldlM_newLinear_ok vk.fixedCommitments.size _ ?_ ?_ _ ?_ _ ?_ ?_ x _ _ ?_
    · intro st c e hc
      exact ⟨vk.fixedCommitments[c], CommitmentLabel.fixed c, by simp [hc]⟩
    · intro st e
      rfl
    · refine keys_foldl_groupedAdd (fun k => ∀ c, k = some c → c < vk.fixedCommitments.size) y _
        ?_ _ (by simp)
      intro e he
      exact hrange e (by simpa using he)
    · simp [length_foldl_limbScalars]
    · simp
    · -- Step 3.
      have hfst := congrArg Prod.fst (noneSum_foldl_groupedAdd y es.toList.reverse ([], 1))
      simp only [] at hfst
      rw [zero_sub, hfst, show noneSum ([] : List (Option ℕ × F)) = 0 from rfl,
        revFold_map_eq_sum]
      dsimp only
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_ite]

/-! ## The deterministic core of the layer -/

/-- **In words:** if the check at `x` passes and neither `y` nor `x` is bad, every identity of
    the flat list vanishes on the rows. **Proof:** contrapositive of the two bad sets. -/
theorem identities_vanish_of_check {ω : F} {n ℓ : ℕ} (I : List F[X]) (h : Fin ℓ → F[X]) (y x : F)
    (hcheck : QuotientCheck n (combine I y) h x) (hy : y ∉ badY ω n I)
    (hx : x ∉ badX ω n (combine I y) h) : ∀ P ∈ I, ZeroOnRows ω n P := by
  -- [proved] `x` not bad and the check passes ⇒ the combination vanishes; `y` not bad ⇒ each does.
  have hN : ZeroOnRows ω n (combine I y) := by
    by_contra hN
    exact hx (Or.inr ⟨hcheck, hN⟩)
  by_contra hI
  exact hy ⟨hN, hI⟩

/-- The trash identities in the verifier's order, for trash polynomials `t`. -/
noncomputable def trashIdentities (env : PolyEnv F) (cs : ConstraintSystem F) (r : F)
    (t : Fin cs.trashcans.size → F[X]) : List F[X] :=
  List.ofFn fun i => trashIdentity env cs.trashcans[i] r (t i)

/-- **In words (layer B's core, SPEC §6.1 "quotient layer" and "arguments: trash"):** if the
    check at `x` passes on the flat list `gates ++ perm ++ lookup ++ trash` (verifier's order,
    `Verifier.lean:386`), the selectors are linear, and none of `r`, `y`, `x` is bad, then the
    gates hold on all rows, the trash relation holds, and the permutation and lookup identities
    vanish on the rows (handed to layers C and D).
    **Hypotheses:** `hω`, `hI` the rows and the tables; `hlin` (`KeyOf.selectors`, §10.2);
    `hcheck` (from layers A and E via `linearization_iff`); `hr`, `hy`, `hx` the challenges.
    **Does not say:** how likely the bad sets are (`atMost_badTrashAll`, `atMost_badY`,
    `atMost_badX`). **Proof:** `identities_vanish_of_check`, then `gateIdentities_zeroOnRows_iff`,
    and `claim_of_not_mem_bad` with `badTrashAll`. -/
theorem vanishing_layer_sound (env : PolyEnv F) (Cir : Circuit F) (chal inst : Array F)
    (w : Assignment F) (hω : IsPrimitiveRoot env.ω Cir.n)
    (hI : Interpolates env (Cir.tables chal inst w) Cir.n) (hlin : SelectorsLinear Cir.cs)
    (perm lookup : List F[X]) (r : F) (t : Fin Cir.cs.trashcans.size → F[X]) {ℓ : ℕ}
    (h : Fin ℓ → F[X]) (y x : F)
    (hcheck : QuotientCheck Cir.n
      (combine (gateIdentities env Cir.cs ++ perm ++ lookup ++ trashIdentities env Cir.cs r t) y)
      h x)
    (hr : r ∉ badTrashAll env Cir.cs Cir.n)
    (hy : y ∉ badY env.ω Cir.n (gateIdentities env Cir.cs ++ perm ++ lookup ++
      trashIdentities env Cir.cs r t))
    (hx : x ∉ badX env.ω Cir.n
      (combine (gateIdentities env Cir.cs ++ perm ++ lookup ++ trashIdentities env Cir.cs r t) y)
      h) :
    GatesHold Cir chal inst w ∧ (∀ τ ∈ Cir.cs.trashcans, TrashHoldsOn env τ Cir.n) ∧
      (∀ P ∈ perm, ZeroOnRows env.ω Cir.n P) ∧ (∀ P ∈ lookup, ZeroOnRows env.ω Cir.n P) := by
  -- `identities_vanish_of_check` on the flat list; `List.mem_append`; gates by
  -- `gateIdentities_zeroOnRows_iff`; trash: each identity vanishes for `t i`, so `r ∈ badTrashAll`
  -- unless the relation holds.
  have hall := identities_vanish_of_check _ h y x hcheck hy hx
  refine ⟨?_, ?_, fun P hP => hall P (by simp [hP]), fun P hP => hall P (by simp [hP])⟩
  · exact (gateIdentities_zeroOnRows_iff env Cir chal inst w hω hI hlin).1
      fun P hP => hall P (by simp [hP])
  · -- Every trashcan's identity vanishes for its trash polynomial `t i`.
    have hex : ∀ τ ∈ Cir.cs.trashcans, ∃ t' : F[X],
        ZeroOnRows env.ω Cir.n (trashIdentity env τ r t') := by
      intro τ hτ
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hτ
      refine ⟨t ⟨i, hi⟩, hall _ ?_⟩
      simp only [List.mem_append]
      exact Or.inr (List.mem_ofFn.2 ⟨⟨i, hi⟩, rfl⟩)
    by_contra hbad
    exact hr ⟨hex, hbad⟩

/-! ## Non-vacuity -/

section Example

/-- `17` is prime, for the examples over `ZMod 17`. -/
local instance fact17'' : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The count `n` of the domain part of `badX` is attained: `x ^ 4 = 1` has four solutions in
    `ZMod 17`. -/
example : ((Finset.univ : Finset (ZMod 17)).filter fun x => x ^ 4 = 1).card = 4 := by decide

/-- The `y` bound `m - 1 = 1` is attained: for the values `(1, -3)` at a row only `y = 3` cancels. -/
example : ((Finset.univ : Finset (ZMod 17)).filter fun y => y * 1 + (-3) = 0).card = 1 := by
  decide

end Example

end Midfall.Security.Vanishing
