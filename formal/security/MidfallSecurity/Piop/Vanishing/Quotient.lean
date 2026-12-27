import Midfall.Reference.Exec.Linearization
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.Coprime.Lemmas
import MidfallSecurity.Piop.Vanishing.Trash
import Midfall.Proofs.Algebra.Stages.Entry.Lagrange
import Midfall.Proofs.Quotient.Gates

/-!
# Midfall.Security.Vanishing.Quotient: powers of `y`, the quotient at `x`, the linearisation

## What this file is
The combination of the flat list of identities by powers of `y` (identity `j` of `m` gets
`y^(m-1-j)`, `Exec/Linearization.lean:108-112`), the quotient check at `x` from the limbs
(`Verifier.lean:890-898`), the linearisation claim (`Linearization.lean:88-133`) and its
equivalence with the folded identity at `x`, and the deterministic core of the layer.

## What it is for
Chapter B, items 4 to 8, and the assembly glue of §8: degrees (B2), the Lagrange triple (B3), the
verifier's flat list at `x` (B4).

## Where it sits
Imports `Trash`, the Reference `Exec/Linearization`, Mathlib's `X_pow_sub_C_eq_prod`
(`FieldTheory/KummerExtension`) and `Finset.prod_dvd_of_coprime` (`RingTheory/Coprime/Lemmas`),
and from the main package `Proofs/Algebra/Stages/Entry/Lagrange` (`lIRange_table`, `lagValueT`,
`rowRootT`) and `Proofs/Quotient/Gates` (`refGates`, `mapExceptArray_ok`). Not
`Proofs/Algebra/Stages/QuotientV/Identities`: its built file is older than its source (2026-12-27),
so `partiallyEvaluateIdentities_run` copies its `identities_run`. Used by the assembly (layer F).

## Main declarations
`combine`, `badY`, `atMost_badY`, `zeroOnRows_combine`, `revFold_map_eq_sum`, `revFold_eq_sum`,
`recombine`, `QuotientCheck`, `eval_recombine`, `badX`, `atMost_badX`, `zeroOnRows_iff_dvd`,
`natDegree_residual_le`, `quotientCheck_of_eq`, `linearization_iff_of_eq`, `linearization_iff`,
`noneSum` and the lemmas of the grouped fold, `computeLinearizationCommitment_ok`,
`identities_vanish_of_check`, `vanishing_layer_sound`.
Degrees (§8, B2): `natDegree_combine_le`, `natDegree_residual_combine_le`,
`natDegree_gateIdentity_le`, `natDegree_gateIdentities_le`, `natDegree_trashIdentity_le`,
`natDegree_trashIdentities_le`, `natDegree_interpolate_le`, `natDegree_polyEnv_le`.
The Lagrange triple (B3): `eval_basis_of_pow_ne_one`, `rowRootT_eq`, `sum_map_range`,
`lagrangeTriple_eq_values`, `lagrangeTriple_eq_basis`.
The verifier's list at `x` (B4): `foldEntry`, `EntriesTrue`, `sum_foldEntry_eq_eval_combine`,
`quotientCheck_of_linearization`, `gateEntries`, `firstSimple_index_eq_head`,
`evalsTrue_eraseSimple`, `foldlM_append_ok`, `refGates_eq_gateEntries`, `gateEntries_true`,
`trashCompressed_eraseSimple`, `trashIdentity_eraseSimple`, `trash_expressions_eq_erase`,
`trash_expressions_eq_identity`, `trashValue`, `trash_flatMap_eq`, `identityEntries`,
`identityEntries_true`, `partiallyEvaluateIdentities_run`, `partiallyEvaluateIdentities_eq`.

## How to read it
Every proof is complete (2026-12-27); each is preceded by its strategy. `zeroOnRows_iff_dvd` is the
prototype `security-prototypes/counting-core/RootCount.lean`
(`forall_eval_pow_eq_zero_iff_X_pow_sub_one_dvd`), copied.

## What it does not do
The opening argument (layer E) that turns acceptance into the linearisation claim; the permutation
and lookup identities themselves (layers C, D), which enter as lists of polynomials and, at `x`,
as hypotheses of `partiallyEvaluateIdentities_eq`; that `readFixedEvals` returns the arrays of
`evalsTrue_eraseSimple` (layer A).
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

/-! ## Degrees (assembly glue, chapter B §8, item B2) -/

/-- **A combination by powers of `y` keeps a common degree bound.**
    * In words: if every polynomial of the list `I` has degree at most `Δ`, so has `combine I y`.
    * Hypotheses: `h`, the bound on each entry.
    * Does not say: anything about the degree of a single entry.
    * Proof: `natDegree_sum_le_of_forall_le`; each term is a constant times an entry
      (`natDegree_C_mul_le`). Used by `natDegree_residual_combine_le`. -/
theorem natDegree_combine_le (I : List F[X]) (y : F) {Δ : ℕ} (h : ∀ P ∈ I, P.natDegree ≤ Δ) :
    (combine I y).natDegree ≤ Δ := by
  -- Term by term.
  unfold combine
  exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_le _ _).trans (h _ (List.get_mem I j))

/-- **The residual of the quotient check for the combined identities.**
    * In words: the `hΔ` of `atMost_badX` for `N = combine I y`: if every identity has degree at
      most `Δ`, the limbs at most `D`, and `n + (ℓ - 1)(n - 1) + D ≤ Δ`, then the residual
      `combine I y - (X ^ n - 1) · recombine n h` has degree at most `Δ`.
    * Hypotheses: `hI`, `hh`, `hΔ` as said.
    * Does not say: which `Δ` the setup allows (that is `Rep.deg`, `D < N`).
    * Proof: `natDegree_residual_le` with `natDegree_combine_le`. -/
theorem natDegree_residual_combine_le {n ℓ D Δ : ℕ} (I : List F[X]) (y : F) (h : Fin ℓ → F[X])
    (hI : ∀ P ∈ I, P.natDegree ≤ Δ) (hh : ∀ i, (h i).natDegree ≤ D)
    (hΔ : n + (ℓ - 1) * (n - 1) + D ≤ Δ) :
    (combine I y - (X ^ n - 1) * recombine n h).natDegree ≤ Δ :=
  -- Two earlier lemmas.
  natDegree_residual_le _ h (natDegree_combine_le I y hI) hh hΔ

/-- **The degree of a gate identity.**
    * In words: if every column polynomial of `env` has degree at most `D`, the identity of
      polynomial `P` of gate `g` has degree at most `D + P.degree · D` (the selector, then the
      polynomial with the simple selectors read as `1`).
    * Hypotheses: `hf`, `ha`, `hi`, the column degrees.
    * Does not say: that the bound is attained.
    * Proof: `natDegree_mul_le`; the selector polynomial is a fixed column or `1`; the erased
      environment's fixed columns are columns of `env` or `1`; `natDegree_denotePoly_le`. -/
theorem natDegree_gateIdentity_le (env : PolyEnv F) (cs : ConstraintSystem F) (g : Gate F)
    (P : Expression F) (D : ℕ) (hf : ∀ c, (env.fixed c).natDegree ≤ D)
    (ha : ∀ c, (env.advice c).natDegree ≤ D) (hi : ∀ c, (env.inst c).natDegree ≤ D) :
    (gateIdentity env cs g P).natDegree ≤ D + P.degree * D := by
  -- The two factors.
  have hf' : ∀ c, ((env.eraseSimple cs).fixed c).natDegree ≤ D := by
    intro c
    simp only [PolyEnv.eraseSimple]
    split_ifs
    · simp
    · exact hf c
  have hs : (gateSelectorPoly env g).natDegree ≤ D := by
    unfold gateSelectorPoly
    split
    · exact hf _
    · simp
  exact natDegree_mul_le.trans (Nat.add_le_add hs (natDegree_denotePoly_le _ D hf' ha hi P))

/-- **The degree of all gate identities**, under a bound `Δ` on `D + P.degree · D` for every gate
    polynomial `P`. Proof: `natDegree_gateIdentity_le` on each member of the flat list. -/
theorem natDegree_gateIdentities_le (env : PolyEnv F) (cs : ConstraintSystem F) (D Δ : ℕ)
    (hf : ∀ c, (env.fixed c).natDegree ≤ D) (ha : ∀ c, (env.advice c).natDegree ≤ D)
    (hi : ∀ c, (env.inst c).natDegree ≤ D)
    (hdeg : ∀ g ∈ cs.gates.toList, ∀ P ∈ g.polys.toList, D + P.degree * D ≤ Δ) :
    ∀ Q ∈ gateIdentities env cs, Q.natDegree ≤ Δ := by
  -- Read off the gate and the polynomial of a member.
  intro Q hQ
  obtain ⟨g, hg, hQ⟩ := List.mem_flatMap.1 hQ
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hQ
  exact (natDegree_gateIdentity_le env cs g P D hf ha hi).trans (hdeg g hg P hP)

/-- **The degree of a trash identity.**
    * In words: with columns of degree at most `D` and a trash polynomial of degree at most `Dt`,
      the identity `Σ r^(k-1-i) C_i - (1 - q) t` has degree at most `Δ` if every constraint has
      `C_i.degree · D ≤ Δ` and the selector has `q.degree · D + Dt ≤ Δ`.
    * Hypotheses: `hf`, `ha`, `hi`, `ht` the degrees; `hc`, `hs` the bound.
    * Does not say: that the bound is attained.
    * Proof: `natDegree_sub_le`; the compressed sum term by term (`natDegree_sum_le_of_forall_le`,
      `natDegree_C_mul_le`, `natDegree_denotePoly_le`); `natDegree_mul_le` for `(1 - q) t`. -/
theorem natDegree_trashIdentity_le (env : PolyEnv F) (τ : TrashArgument F) (r : F) (t : F[X])
    (D Dt Δ : ℕ) (hf : ∀ c, (env.fixed c).natDegree ≤ D) (ha : ∀ c, (env.advice c).natDegree ≤ D)
    (hi : ∀ c, (env.inst c).natDegree ≤ D) (ht : t.natDegree ≤ Dt)
    (hc : ∀ c ∈ τ.constraintExpressions, c.degree * D ≤ Δ) (hs : τ.selector.degree * D + Dt ≤ Δ) :
    (trashIdentity env τ r t).natDegree ≤ Δ := by
  -- The compressed sum, then the selector term.
  unfold trashIdentity
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · unfold trashCompressed
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
    exact (natDegree_denotePoly_le env D hf ha hi _).trans (hc _ (Array.getElem_mem _))
  · refine natDegree_mul_le.trans ((Nat.add_le_add_right ?_ _).trans ((Nat.add_le_add_left ht
      _).trans hs))
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_denotePoly_le env D hf ha hi _

/-- **The degree of all trash identities**, for trash polynomials of degree at most `Dt` and the
    bound of `natDegree_trashIdentity_le` on every trash argument. Proof: that lemma on each. -/
theorem natDegree_trashIdentities_le (env : PolyEnv F) (cs : ConstraintSystem F) (r : F)
    (t : Fin cs.trashcans.size → F[X]) (D Dt Δ : ℕ) (hf : ∀ c, (env.fixed c).natDegree ≤ D)
    (ha : ∀ c, (env.advice c).natDegree ≤ D) (hi : ∀ c, (env.inst c).natDegree ≤ D)
    (ht : ∀ i, (t i).natDegree ≤ Dt)
    (hdeg : ∀ τ ∈ cs.trashcans, (∀ c ∈ τ.constraintExpressions, c.degree * D ≤ Δ) ∧
      τ.selector.degree * D + Dt ≤ Δ) :
    ∀ Q ∈ trashIdentities env cs r t, Q.natDegree ≤ Δ := by
  -- Read off the trash argument of a member.
  intro Q hQ
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hQ
  have h := hdeg _ (Array.getElem_mem i.isLt)
  exact natDegree_trashIdentity_le env _ r _ D Dt Δ hf ha hi (ht i) h.1 h.2

/-- **An interpolation on the rows has degree below the number of rows**, so at most `D` when
    `n ≤ D + 1`. Proof: `Lagrange.degree_interpolate_lt` (the rows are distinct), and
    `natDegree_lt_iff_degree_lt` unless the polynomial is `0`. Used by `natDegree_polyEnv_le`. -/
theorem natDegree_interpolate_le {ω : F} {n D : ℕ} (hω : IsPrimitiveRoot ω n) (hD : n ≤ D + 1)
    (f : ℕ → F) : (Lagrange.interpolate (Finset.range n) (fun i => ω ^ i) f).natDegree ≤ D := by
  -- The degree is below `#(range n) = n`.
  have hinj : Set.InjOn (fun i => ω ^ i) (Finset.range n : Set ℕ) := fun a ha c hc hac =>
    hω.pow_inj (Finset.mem_range.1 ha) (Finset.mem_range.1 hc) hac
  by_cases h0 : Lagrange.interpolate (Finset.range n) (fun i => ω ^ i) f = 0
  · rw [h0, natDegree_zero]
    exact Nat.zero_le _
  · have h := Lagrange.degree_interpolate_lt f hinj
    rw [Finset.card_range] at h
    have := (natDegree_lt_iff_degree_lt h0).2 h
    omega

/-- **The columns of a circuit's environment have degree at most `D`**, when `n ≤ D + 1` and the
    advice polynomials have degree at most `D`.
    * Hypotheses: `hω`, the rows are distinct; `hD`; `hadv`.
    * Does not say: anything about the challenges.
    * Proof: fixed and instance columns are interpolations on the rows
      (`natDegree_interpolate_le`); an advice column is `adv c` or `0`. -/
theorem natDegree_polyEnv_le (C : Circuit F) (chal inst : Array F) (adv : ℕ → F[X]) {D : ℕ}
    (hω : IsPrimitiveRoot C.ω C.n) (hD : C.n ≤ D + 1) (hadv : ∀ c, (adv c).natDegree ≤ D) :
    (∀ c, ((C.polyEnv chal inst adv).fixed c).natDegree ≤ D) ∧
      (∀ c, ((C.polyEnv chal inst adv).advice c).natDegree ≤ D) ∧
      (∀ c, ((C.polyEnv chal inst adv).inst c).natDegree ≤ D) := by
  -- Column kind by column kind.
  refine ⟨fun c => natDegree_interpolate_le hω hD _, fun c => ?_,
    fun c => natDegree_interpolate_le hω hD _⟩
  show (if c < C.cs.numAdviceColumns then adv c else 0).natDegree ≤ D
  split_ifs
  · exact hadv c
  · simp

/-! ## The Lagrange values (assembly glue, chapter B §8, item B3) -/

/-- **The Lagrange basis on the roots of unity, at a point off the domain.**
    * In words: for a primitive `n`-th root `ω` and a point `x` with `x ^ n ≠ 1`, the Lagrange
      basis polynomial of row `i` on the rows `ω ^ j`, `j < n`, takes at `x` the value
      `(x ^ n - 1) · n⁻¹ · ω ^ i / (x - ω ^ i)`, the formula the verifier computes (`lagValueT`).
    * Hypotheses: `hω`, `hn` the domain; `hi`, `i` is a row; `hx`, `x` is not a row (on a row the
      formula gives `0`, the basis polynomial `0` or `1`).
    * Does not say: anything at a row.
    * Proof: Mathlib's barycentric form (`Lagrange.eval_basis_not_at_node`): the value is
      `nodal(x) · w_i / (x - ω ^ i)` with `nodal = X ^ n - 1` (`X_pow_sub_C_eq_prod`) and the
      weight `w_i = 1 / nodal'(ω ^ i) = 1 / (n · ω ^ (i (n - 1))) = ω ^ i / n`
      (`Lagrange.nodalWeight_eq_eval_derivative_nodal`, `(ω ^ i) ^ n = 1`). Used by
      `lagrangeTriple_eq_basis`. -/
theorem eval_basis_of_pow_ne_one {ω : F} {n : ℕ} (hω : IsPrimitiveRoot ω n) (hn : 0 < n) {i : ℕ}
    (hi : i < n) {x : F} (hx : x ^ n ≠ 1) :
    (Lagrange.basis (Finset.range n) (fun j => ω ^ j) i).eval x =
      (x ^ n - 1) * (n : F)⁻¹ * ((x - ω ^ i)⁻¹ * ω ^ i) := by
  -- 1. The nodal polynomial of the rows is `X ^ n - 1`. 2. `x` is not the node `ω ^ i`.
  -- 3. The inverse of `(ω ^ i) ^ (n - 1)` is `ω ^ i`. 4. The barycentric form, then `ring`.
  classical
  -- Step 1.
  have hnodal : Lagrange.nodal (Finset.range n) (fun j => ω ^ j) = X ^ n - 1 := by
    rw [Lagrange.nodal_eq]
    have h := X_pow_sub_C_eq_prod hω hn (one_pow n : (1 : F) ^ n = 1)
    simpa using h.symm
  -- Step 2.
  have hxi : x ≠ ω ^ i := by
    rintro rfl
    apply hx
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hmem : i ∈ Finset.range n := Finset.mem_range.2 hi
  -- Step 3.
  have hw : ((ω ^ i) ^ (n - 1))⁻¹ = ω ^ i := by
    have h1 : (ω ^ i) ^ (n - 1) * ω ^ i = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hn, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    exact inv_eq_of_mul_eq_one_right h1
  -- Step 4.
  rw [Lagrange.eval_basis_not_at_node hmem hxi, Lagrange.nodalWeight_eq_eval_derivative_nodal hmem,
    hnodal]
  simp only [eval_sub, eval_pow, eval_X, eval_one, derivative_sub, derivative_X_pow,
    derivative_one, sub_zero, eval_mul, eval_C, mul_inv, hw]
  ring

/-- **The verifier's root of a table entry is a power of `ω`.**
    * In words: the root `ω⁻¹ ^ l · ω ^ e` of entry `e` of a table that starts `l` rows before
      row 0 (`rowRootT`) is `ω ^ (n - l + e)`, for `l ≤ n`.
    * Hypotheses: `hω`, so `ω ^ n = 1`; `hl`.
    * Does not say: that `n - l + e < n`.
    * Proof: `ω⁻¹ ^ l = ω ^ (n - l)` because their product with `ω ^ l` is `1`. -/
theorem rowRootT_eq {ω : F} {n : ℕ} (hω : IsPrimitiveRoot ω n) {l : ℕ} (hl : l ≤ n) (e : ℕ) :
    Midfall.Proofs.Algebra.Stages.rowRootT ω ω⁻¹ l e = ω ^ (n - l + e) := by
  -- The inverse power as a power.
  unfold Midfall.Proofs.Algebra.Stages.rowRootT
  have h : ω⁻¹ ^ l = ω ^ (n - l) := by
    rw [inv_pow]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_add, Nat.add_sub_cancel' hl, hω.pow_eq_one]
  rw [h, pow_add]

/-- A sum over `List.range` is the `Finset` sum over `range`. Used by
    `lagrangeTriple_eq_basis`. Proof: induction on `b` (`List.range_succ`,
    `Finset.sum_range_succ`). -/
theorem sum_map_range (b : ℕ) (f : ℕ → F) :
    ((List.range b).map f).sum = ∑ j ∈ Finset.range b, f j := by
  -- Induction on the length.
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- **`lagrangeTriple` in closed form, for every prime.**
    * In words: the main package's `Entry.lagrangeTriple_eq` (`Proofs/Algebra/Stages/Entry/
      Lagrange.lean`), which is stated at the scalar field of the deployed curve only, for any
      prime `p`: with `b` blinding factors, the Reference's triple is `.ok` of the verifier's
      values (`lagValueT`) of the table entries `0`, `1, …, b` and `b + 1`.
    * Hypotheses: `hb`, the blinding factors; `h`, `ω · ω⁻¹ = 1` as the key records them; `hw`,
      the barycentric weight is `1 / 2 ^ k`.
    * Does not say: that these are values of Lagrange polynomials (`lagrangeTriple_eq_basis`).
    * Proof: the proof of `Entry.lagrangeTriple_eq`, word for word: unfold, `lIRange_table` (stated
      for any field) gives the list of values, then read off its entries `0`, `b + 1` and the
      slice `1, …, b`. -/
theorem lagrangeTriple_eq_values {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (vk : VerifyingKey (Fr p) G₁) {k b : ℕ} (hb : vk.cs.blindingFactors = .ok b)
    (h : vk.domain.omega * vk.domain.omegaInv = 1)
    (hw : vk.domain.barycentricWeight = ((2 ^ k : ℕ) : Fr p)⁻¹) (x : Fr p) :
    lagrangeTriple vk x (x ^ 2 ^ k) =
      let v := fun e => Midfall.Proofs.Algebra.Stages.lagValueT k x
        (Midfall.Proofs.Algebra.Stages.rowRootT vk.domain.omega vk.domain.omegaInv (b + 1) e)
      .ok ⟨v 0, ((List.range b).map fun j => v (1 + j)).sum, v (b + 1)⟩ := by
  -- As `Entry.lagrangeTriple_eq`: the list of values, its size, its entries, its slice.
  unfold lagrangeTriple
  simp only [Midfall.Proofs.Algebra.Stages.Entry.cast_range, List.map_map, Function.comp_def]
  simp only [hb, bind, Except.bind]
  generalize hv : (fun e => Midfall.Proofs.Algebra.Stages.lagValueT k x
    (Midfall.Proofs.Algebra.Stages.rowRootT vk.domain.omega vk.domain.omegaInv (b + 1) e)) = v
  have hl := Midfall.Proofs.Algebra.Stages.Entry.lIRange_table h hw x (b + 1) (b + 2)
  rw [hv] at hl
  generalize vk.domain.lIRange x (x ^ 2 ^ k)
    ((List.range (b + 2)).map fun i : ℕ => -((b + 1 : ℕ) : ℤ) + (i : ℤ)) = L at hl ⊢
  have hs : L.size = b + 2 := by rw [← Array.length_toList, hl]; simp
  have hg : ∀ i < b + 2, L[i]! = v i := by
    intro i hi
    rw [getElem!_pos L i (by omega), ← Array.getElem_toList]
    simp only [hl, List.getElem_map, List.getElem_range]
  have hm : (L.toList.drop 1).take b = (List.range b).map fun j => v (1 + j) := by
    rw [hl, List.range_succ_eq_map, List.map_cons, List.drop_succ_cons, List.drop_zero,
      List.map_map, ← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_succ _)]
    exact List.map_congr_left fun j _ => congrArg v (Nat.add_comm j 1)
  simp only [hs, beq_self_eq_true, hg 0 (by omega), hg (b + 1) (by omega), hm,
    ← List.sum_eq_foldl, ite_true]
  subst hv
  rfl

/-- **The Lagrange triple is the three Lagrange values that layer C's bridge expects.**
    * In words: for a key whose domain is in order (`DomainOk`, `n = 2 ^ k` rows, generator `ω`),
      with `b` blinding factors, `b + 1 < n`, and a point `x` off the domain, the Reference's
      `lagrangeTriple vk x (x ^ n)` succeeds with `l_last = L_{n-(b+1)}(x)`,
      `l_blind = Σ_{r ∈ [n-b, n)} L_r(x)` and `l_0 = L_0(x)`, where `L_r` is the Lagrange basis
      polynomial of row `r` (layer C's `lag ω n r`, by definition). These are the hypotheses
      `hlLast`, `hlBlind`, `hl0` of `Permutation.expressions_eq_eval`.
    * Hypotheses: `hd` (`KeyOf.domain`); `hb`, `hbn` (`KeyShape.blinding`); `hx`, `x` is not a
      row (`badX` contains the rows: there the Reference's values are all `0`).
    * Does not say: anything at a row of the domain.
    * Proof: `lagrangeTriple_eq_values`; each root of a table entry is `ω ^ (n - (b + 1) + e)`
      (`rowRootT_eq`); entry `0` is row `n - (b + 1)`, entry `b + 1` is row `n`, that is row `0`,
      entries `1 + j` are the rows `n - b + j`; each value is the basis polynomial's
      (`eval_basis_of_pow_ne_one`); the slice is the sum over `[n - b, n)`
      (`Finset.sum_Ico_eq_sum_range`). -/
theorem lagrangeTriple_eq_basis {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (vk : VerifyingKey (Fr p) G₁) {k b : ℕ} {ω : Fr p} (hd : DomainOk vk.domain k ω)
    (hb : vk.cs.blindingFactors = .ok b) (hbn : b + 1 < 2 ^ k) (x : Fr p) (hx : x ^ 2 ^ k ≠ 1) :
    lagrangeTriple vk x (x ^ 2 ^ k) = .ok
      { lLast := (Lagrange.basis (Finset.range (2 ^ k)) (fun j => ω ^ j) (2 ^ k - (b + 1))).eval x,
        lBlind := ∑ r ∈ Finset.Ico (2 ^ k - b) (2 ^ k),
          (Lagrange.basis (Finset.range (2 ^ k)) (fun j => ω ^ j) r).eval x,
        l0 := (Lagrange.basis (Finset.range (2 ^ k)) (fun j => ω ^ j) 0).eval x } := by
  -- 1. The values of the table entries (`lagrangeTriple_eq_values`), their roots as powers of
  -- `ω` (`rowRootT_eq`). 2. A value on a row is the basis polynomial's. 3. The three fields.
  have hω := hd.primitive
  have hn : 0 < 2 ^ k := Nat.two_pow_pos k
  -- Step 1.
  have h1 : vk.domain.omega * vk.domain.omegaInv = 1 := by
    rw [hd.omega, hd.omegaInv]
    exact mul_inv_cancel₀ (hω.ne_zero hn.ne')
  rw [lagrangeTriple_eq_values vk hb h1 hd.bary x]
  simp only [hd.omega, hd.omegaInv, rowRootT_eq hω hbn.le]
  -- Step 2.
  have hval : ∀ j < 2 ^ k, Midfall.Proofs.Algebra.Stages.lagValueT k x (ω ^ j) =
      (Lagrange.basis (Finset.range (2 ^ k)) (fun j => ω ^ j) j).eval x := by
    intro j hj
    rw [eval_basis_of_pow_ne_one hω hn hj hx]
    rfl
  have hl0 : 2 ^ k - (b + 1) + (b + 1) = 2 ^ k := Nat.sub_add_cancel hbn.le
  -- Step 3: `l_last`, `l_blind`, `l_0`.
  congr 2
  · rw [Nat.add_zero, hval _ (by omega)]
  · rw [sum_map_range, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by congr 1; omega) fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [show 2 ^ k - (b + 1) + (1 + j) = 2 ^ k - b + j by omega, hval _ (by omega)]
  · rw [hl0, hω.pow_eq_one, ← pow_zero ω, hval 0 hn]

/-! ## The verifier's list at `x` (assembly glue, chapter B §8, item B4) -/

/-! ### Entries and the folded identity -/

/-- **The folded value of an entry** of the verifier's list: `qs s · e` for an entry `(some s, e)`
    (a gate term, multiplied by the value `qs s` of its selector column), `e` for `(none, e)`. The
    folded entry of `linearization_iff`. -/
def foldEntry (qs : ℕ → F) (en : Option ℕ × F) : F :=
  match en.1 with
  | some s => qs s * en.2
  | none => en.2

/-- **The entries are the identities at `x`**: the list of entries and the list of polynomials
    have the same length, and entry by entry the folded value is the polynomial's value at `x`. -/
def EntriesTrue (qs : ℕ → F) (x : F) (es : List (Option ℕ × F)) (I : List F[X]) : Prop :=
  List.Forall₂ (fun en P => foldEntry qs en = P.eval x) es I

/-- **The folded sum of true entries is the combination at `x`.**
    * In words: if the entries `es` are the identities `I` at `x` (`EntriesTrue`), the sum
      `Σ_j y^(m-1-j) · foldEntry qs es_j` over the `m` entries is `(combine I y)(x)`.
    * Hypotheses: `h`.
    * Does not say: anything about entries that are not true.
    * Proof: the lengths agree (`Forall₂.length_eq`); reindex the sum along `finCongr`; term by
      term by `List.forall₂_iff_get`. Used by `quotientCheck_of_linearization`. -/
theorem sum_foldEntry_eq_eval_combine (qs : ℕ → F) (x y : F) (es : Array (Option ℕ × F))
    (I : List F[X]) (h : EntriesTrue qs x es.toList I) :
    ∑ j : Fin es.size, y ^ (es.size - 1 - j.val) * foldEntry qs es[j] = (combine I y).eval x := by
  -- Lengths, then term by term.
  have hlen : es.size = I.length := by rw [← h.length_eq, Array.length_toList]
  have hget : ∀ j : Fin es.size, foldEntry qs es[j] = (I.get (finCongr hlen j)).eval x := by
    intro j
    have := (List.forall₂_iff_get.1 h).2 j.val (by simp) (hlen ▸ j.isLt)
    simpa using this
  unfold combine
  rw [eval_finsetSum]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun j => ?_
  rw [eval_mul, eval_C, hget j]
  simp [hlen]

/-- **The linearisation claim on true entries is the quotient check of the combination.**
    * In words: let the entries `es` (the verifier's list, `partiallyEvaluateIdentities`) be the
      identities `I` at `x`, with the selector values `qs`. If the linear commitment of the
      verifier opens at `x` as `linearization_iff` says (left side, limb values `(h i)(x)`), then
      `QuotientCheck n (combine I y) h x` holds: the hypothesis `hcheck` of `vanishing_layer_sound`.
    * Hypotheses: `htag`, every tag is in `sels` (the selector columns of the linearisation);
      `hE`, the entries are true; `hlin`, the opening (layer E).
    * Does not say: that the opening holds, nor that `qs s` is the value of a selector
      commitment (layer E).
    * Proof: `linearization_iff_of_eq` with the folded entry `foldEntry qs es_j`, then
      `sum_foldEntry_eq_eval_combine`. -/
theorem quotientCheck_of_linearization {ℓ : ℕ} (n : ℕ) (x y : F) (es : Array (Option ℕ × F))
    (I : List F[X]) (sels : Finset ℕ) (htag : ∀ (j : Fin es.size) s, es[j].1 = some s → s ∈ sels)
    (qs : ℕ → F) (h : Fin ℓ → F[X]) (hE : EntriesTrue qs x es.toList I)
    (hlin : (∑ i : Fin ℓ, (1 - x ^ n) * (x ^ (n - 1)) ^ i.val * (h i).eval x)
        + ∑ s ∈ sels, (∑ j ∈ Finset.univ.filter (fun j : Fin es.size => es[j].1 = some s),
              y ^ (es.size - 1 - j.val) * es[j].2) * qs s
      = - ∑ j ∈ Finset.univ.filter (fun j : Fin es.size => es[j].1 = none),
          y ^ (es.size - 1 - j.val) * es[j].2) :
    QuotientCheck n (combine I y) h x := by
  -- Lemma L with `M j = foldEntry qs es_j`; then the folded sum is the combination at `x`.
  have h1 := (linearization_iff_of_eq n x y (fun j : Fin es.size => es[j].2)
    (fun j => foldEntry qs es[j]) (fun j => es[j].1) sels htag qs (fun i => (h i).eval x)
    (fun j s hs => by simp only [foldEntry, hs]) (fun j hs => by simp only [foldEntry, hs])).1 hlin
  unfold QuotientCheck
  rw [← sum_foldEntry_eq_eval_combine qs x y es I hE, h1]

/-- `Forall₂` of two `flatMap`s over the same list, from `Forall₂` of the images of each element.
    Used by `gateEntries_true`. Proof: induction on the list, `List.rel_append`. -/
theorem forall₂_flatMap {α γ δ : Type} {R : γ → δ → Prop} (l : List α) (f : α → List γ)
    (g : α → List δ) (h : ∀ a ∈ l, List.Forall₂ R (f a) (g a)) :
    List.Forall₂ R (l.flatMap f) (l.flatMap g) := by
  -- Induction on `l`.
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact List.rel_append (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- Untagged entries `(none, P(x))` are true for the polynomials `P`. Used by
    `identityEntries_true`. Proof: `foldEntry` of an untagged entry is its value. -/
theorem entriesTrue_none (qs : ℕ → F) (x : F) (L : List F[X]) :
    EntriesTrue qs x ((L.map (eval x)).map fun v => ((none : Option ℕ), v)) L := by
  -- Entry by entry, by definition.
  unfold EntriesTrue
  rw [List.map_map]
  exact List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun P _ => rfl)

/-! ### Gates -/

/-- **The verifier's gate entries**: for each gate, for each of its polynomials, the tag
    `(firstSimple g).map index` (the fixed column of the gate's first simple selector) and the value
    at `x` of the polynomial with the simple selectors read as `1`. -/
noncomputable def gateEntries (env : PolyEnv F) (cs : ConstraintSystem F) (x : F) :
    List (Option ℕ × F) :=
  cs.gates.toList.flatMap fun g => g.polys.toList.map fun P =>
    ((Midfall.Spec.firstSimple g).map (·.index), (denotePoly (env.eraseSimple cs) P).eval x)

omit [Field F] in
/-- **A gate's tag is its first simple selector.**
    * In words: the head of the list of the indices of a gate's simple queried selectors (what
      the verifier attaches to the gate's terms, `Verifier.lean:361-363`) is the index of
      `firstSimple g`.
    * Hypotheses: none.
    * Does not say: that the selector column holds a simple selector.
    * Proof: `List.head?_map`, `List.head?_filter` (the head of a filter is `find?`). -/
theorem firstSimple_index_eq_head (g : Gate F) :
    (Midfall.Spec.firstSimple g).map (·.index) =
      ((g.queriedSelectors.toList.filter (fun s => s.isSimple)).map (fun s => s.index)).head? := by
  -- Two list lemmas.
  rw [List.head?_map, List.head?_filter]
  rfl

/-- **The fixed evaluations of the verifier give true arrays for the erased environment.**
    * In words: arrays that hold, at each fixed query, `1` if its column holds a simple selector
      and the true value at the rotated point otherwise (what `readFixedEvals` produces from true
      openings, `Verifier.lean:737-751`), and true advice, instance and challenge values, are
      `EvalsTrue` for `env.eraseSimple cs`.
    * Hypotheses: `hfix`, `hadv`, `hinst`, `hchal`, the arrays.
    * Does not say: that `readFixedEvals` returns such an array (layer A).
    * Proof: the fixed field by cases on the column (`eval_one`); the others are those of `env`
      (`eraseSimple` changes the fixed columns only). -/
theorem evalsTrue_eraseSimple (env : PolyEnv F) (cs : ConstraintSystem F) (x : F)
    (ae fe ie ch : Array F)
    (hfix : ∀ (i : ℕ) (q : Column × Rotation), cs.fixedQueries[i]? = some q →
      fe[i]? = some (if cs.hasSimpleSelectorCol q.1.index then 1
        else (env.fixed q.1.index).eval (env.ω ^ q.2.int * x)))
    (hadv : ∀ (i : ℕ) (q : Column × Rotation), cs.adviceQueries[i]? = some q →
      ae[i]? = some ((env.advice q.1.index).eval (env.ω ^ q.2.int * x)))
    (hinst : ∀ (i : ℕ) (q : Column × Rotation), cs.instanceQueries[i]? = some q →
      ie[i]? = some ((env.inst q.1.index).eval (env.ω ^ q.2.int * x)))
    (hchal : ∀ i : ℕ, i < cs.numChallenges → ch[i]? = some (env.chal i)) :
    EvalsTrue (env.eraseSimple cs) cs x ae fe ie ch where
  -- Field by field.
  fixed i q hq := by
    rw [hfix i q hq]
    simp only [PolyEnv.eraseSimple]
    split_ifs <;> simp
  advice := hadv
  inst := hinst
  chal := hchal

/-- **A monadic fold that appends a list per element.**
    * In words: if each step appends `g b` to the accumulator without a fault, the fold appends
      the concatenation of the `g b`, without a fault.
    * Hypotheses: `hf`, each step.
    * Does not say: which fault is raised otherwise.
    * Proof: induction on the list, the accumulator generalised. Used by
      `refGates_eq_gateEntries` and `partiallyEvaluateIdentities_eq`. -/
theorem foldlM_append_ok {α β ε : Type} (f : Array α → β → Except ε (Array α)) (g : β → List α)
    (l : List β) (hf : ∀ acc, ∀ b ∈ l, f acc b = .ok (acc ++ (g b).toArray)) (acc : Array α) :
    l.foldlM f acc = .ok (acc ++ (l.flatMap g).toArray) := by
  -- Induction on `l`.
  induction l generalizing acc with
  | nil => simp [pure, Except.pure]
  | cons b l ih =>
    rw [List.foldlM_cons, hf acc b (by simp)]
    simp only [bind, Except.bind]
    rw [ih (fun acc' b' hb' => hf acc' b' (by simp [hb']))]
    simp

/-- **The verifier's gate terms are the gate entries.**
    * In words: with true arrays for the erased environment and readable gate polynomials, the
      Reference's walk over the gates (`refGates`, word for word the `gateTerms` of
      `partiallyEvaluateIdentities`, `Verifier.lean:356-365`) succeeds with `gateEntries`.
    * Hypotheses: `hE`, the arrays (`evalsTrue_eraseSimple`); `hread`, every gate polynomial is
      readable (`KeyOf.queries`).
    * Does not say: anything about the other families.
    * Proof: `foldlM_append_ok`; in one gate, the polynomials evaluate to their denotations
      (`mapExceptArray_ok`, `evaluate_verifierCallbacks_eq`), and the tag is `firstSimple`
      (`firstSimple_index_eq_head`, by cases on the list of simple selectors). -/
theorem refGates_eq_gateEntries {p : ℕ} [Fact (Nat.Prime p)] (env : PolyEnv (Fr p))
    (cs : ConstraintSystem (Fr p)) (x : Fr p) (ae fe ie ch : Array (Fr p))
    (hE : EvalsTrue (env.eraseSimple cs) cs x ae fe ie ch)
    (hread : ∀ g ∈ cs.gates.toList, ∀ P ∈ g.polys.toList, P.readable cs = true) :
    Midfall.Proofs.Quotient.refGates (Expression.verifierCallbacks ae fe ie ch) cs.gates =
      .ok (gateEntries env cs x).toArray := by
  -- 1. The fold, gate by gate. 2. One gate's values. 3. Its tag.
  unfold Midfall.Proofs.Quotient.refGates gateEntries
  -- Step 1.
  rw [foldlM_append_ok _ (fun g => g.polys.toList.map fun P =>
    ((Midfall.Spec.firstSimple g).map (·.index), (denotePoly (env.eraseSimple cs) P).eval x)) _ ?_
    #[]]
  · simp
  intro acc g hg
  -- Step 2.
  have hm : mapExceptArray
      (fun poly => Expression.evaluate (Expression.verifierCallbacks ae fe ie ch) poly)
      g.polynomials = .ok (g.polys.toList.map fun P =>
        (denotePoly (env.eraseSimple cs) P).eval x).toArray :=
    Midfall.Proofs.Quotient.mapExceptArray_ok (List.forall₂_map_right_iff.2 (List.forall₂_same.2
      fun P hP => evaluate_verifierCallbacks_eq _ cs x ae fe ie ch hE P (hread g hg P hP)))
  simp only [hm, bind, Except.bind, pure, Except.pure]
  -- Step 3.
  have hfs := firstSimple_index_eq_head g
  split
  · rename_i y ys heq
    rw [heq] at hfs
    simp only [List.head?_cons] at hfs
    simp [hfs, List.map_map, Function.comp_def]
  · rename_i heq
    rw [heq] at hfs
    simp only [List.head?_nil] at hfs
    simp [hfs, List.map_map, Function.comp_def]

/-- **The gate entries are the gate identities at `x`**, with the selector values
    `qs s = (env.fixed s)(x)`.
    * Hypotheses: none.
    * Does not say: that `qs s` is what the verifier opens (layer E).
    * Proof: `forall₂_flatMap` over the gates, then over the polynomials; an entry with tag
      `some s` folds to `fixed_s(x) · P̃(x)`, an untagged one to `P̃(x)`, which is
      `gateIdentity` at `x` (`gateSelectorPoly` is `fixed s` or `1`). -/
theorem gateEntries_true (env : PolyEnv F) (cs : ConstraintSystem F) (x : F) :
    EntriesTrue (fun s => (env.fixed s).eval x) x (gateEntries env cs x)
      (gateIdentities env cs) := by
  -- Gate by gate, polynomial by polynomial, then a case on the first simple selector.
  unfold EntriesTrue gateEntries gateIdentities
  refine forall₂_flatMap _ _ _ fun g _ => ?_
  refine List.forall₂_map_left_iff.2
    (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun P _ => ?_))
  unfold foldEntry gateIdentity gateSelectorPoly
  cases Midfall.Spec.firstSimple g <;> simp

/-! ### Trash -/

/-- **Erasing the simple selectors does not change a trash compression without them.**
    Hypotheses: `hns`, no constraint queries a simple selector (Core's `SelectorsLinear`, third
    conjunct). Proof: term by term, `denotePoly_eraseSimple_of_noSimple`. -/
theorem trashCompressed_eraseSimple (env : PolyEnv F) (cs : ConstraintSystem F)
    (τ : TrashArgument F) (r : F) (hns : ∀ c ∈ τ.constraintExpressions, noSimple cs c = true) :
    trashCompressed (env.eraseSimple cs) τ r = trashCompressed env τ r := by
  -- Term by term.
  unfold trashCompressed
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [denotePoly_eraseSimple_of_noSimple env cs τ.constraintExpressions[i]
    (hns _ (Array.getElem_mem i.isLt))]

/-- **Erasing the simple selectors does not change a trash identity without them.**
    * In words: the identity of a trash argument whose selector and constraints query no
      simple-selector column is the same for `env` and `env.eraseSimple cs`.
    * Hypotheses: `hns` (Core's `SelectorsLinear`, third conjunct).
    * Does not say: anything otherwise.
    * Proof: `trashCompressed_eraseSimple` and `denotePoly_eraseSimple_of_noSimple`. -/
theorem trashIdentity_eraseSimple (env : PolyEnv F) (cs : ConstraintSystem F)
    (τ : TrashArgument F) (r : F) (t : F[X])
    (hns : noSimple cs τ.selector = true ∧ ∀ c ∈ τ.constraintExpressions, noSimple cs c = true) :
    trashIdentity (env.eraseSimple cs) τ r t = trashIdentity env τ r t := by
  -- The two parts of the identity.
  unfold trashIdentity
  rw [trashCompressed_eraseSimple env cs τ r hns.2, denotePoly_eraseSimple_of_noSimple env cs _ hns.1]

/-- **The verifier's trash value, with the erased arrays.**
    * In words: as `trash_expressions_eq`, for the arrays the verifier really holds (simple
      selectors read as `1`): if the trash argument queries no simple selector, its value is that
      of `env`.
    * Hypotheses: `hE` for the erased environment; `hread`; `hns`.
    * Does not say: that the trash value read is the trash polynomial's (`hte` below).
    * Proof: `trash_expressions_eq` for `env.eraseSimple cs`, then the erasure changes nothing. -/
theorem trash_expressions_eq_erase {p : ℕ} [Fact (Nat.Prime p)] (env : PolyEnv (Fr p))
    (cs : ConstraintSystem (Fr p)) (τ : TrashArgument (Fr p)) (r x : Fr p) (ev : Trash.Eval (Fr p))
    (ae fe ie ch : Array (Fr p)) (hE : EvalsTrue (env.eraseSimple cs) cs x ae fe ie ch)
    (hread : τ.selector.readable cs = true ∧ ∀ c ∈ τ.constraintExpressions, c.readable cs = true)
    (hns : noSimple cs τ.selector = true ∧ ∀ c ∈ τ.constraintExpressions, noSimple cs c = true) :
    Trash.expressions ev τ r ae fe ie ch
      = .ok #[(trashCompressed env τ r).eval x
          - (1 - (denotePoly env τ.selector).eval x) * ev.trashEval] := by
  -- `trash_expressions_eq`, then remove the erasure.
  rw [trash_expressions_eq (env.eraseSimple cs) cs τ r x ev ae fe ie ch hE hread,
    trashCompressed_eraseSimple env cs τ r hns.2, denotePoly_eraseSimple_of_noSimple env cs _ hns.1]

/-- **The verifier's trash value is the trash identity at `x`**, when the trash value read is
    `t(x)`. Hypotheses: as `trash_expressions_eq_erase`, and `ht`. Proof: that lemma, `eval_sub`,
    `eval_mul`. -/
theorem trash_expressions_eq_identity {p : ℕ} [Fact (Nat.Prime p)] (env : PolyEnv (Fr p))
    (cs : ConstraintSystem (Fr p)) (τ : TrashArgument (Fr p)) (r x : Fr p) (ev : Trash.Eval (Fr p))
    (t : (Fr p)[X]) (ae fe ie ch : Array (Fr p))
    (hE : EvalsTrue (env.eraseSimple cs) cs x ae fe ie ch)
    (hread : τ.selector.readable cs = true ∧ ∀ c ∈ τ.constraintExpressions, c.readable cs = true)
    (hns : noSimple cs τ.selector = true ∧ ∀ c ∈ τ.constraintExpressions, noSimple cs c = true)
    (ht : ev.trashEval = t.eval x) :
    Trash.expressions ev τ r ae fe ie ch = .ok #[(trashIdentity env τ r t).eval x] := by
  -- Evaluate the identity.
  rw [trash_expressions_eq_erase env cs τ r x ev ae fe ie ch hE hread hns, ht]
  simp [trashIdentity]

/-- The value of one trash argument from its read evaluation: `Σ r^(k-1-i) C_i(x) - (1 - q(x)) e`,
    with `e` the trash value read. -/
noncomputable def trashValue (env : PolyEnv F) (r x : F) (pr : Trash.Eval F × TrashArgument F) :
    F :=
  (trashCompressed env pr.2 r).eval x - (1 - (denotePoly env pr.2.selector).eval x) * pr.1.trashEval

/-- `flatMap` of singletons is `map`. Used by `trash_flatMap_eq`. Proof: induction. -/
theorem flatMap_singleton_eq_map {α β : Type} (l : List α) (f : α → β) :
    (l.flatMap fun a => [f a]) = l.map f := by
  -- Induction on `l`.
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- **The trash values of the verifier are the trash identities at `x`.**
    * In words: if there is one trash value per trash argument and value `i` is `(t i)(x)`, the
      values of the zipped list (`Verifier.lean:378-382`) are the trash identities at `x`, in
      order.
    * Hypotheses: `hts`, the sizes agree; `hte`, the values read.
    * Does not say: that the values read are those of the trash commitments (layer E).
    * Proof: `List.ext_getElem`; entry `i` of the zip is the pair of the `i`-th value and the
      `i`-th trash argument (`List.getElem_zip`), entry `i` of `trashIdentities` its identity
      (`List.getElem_ofFn`). -/
theorem trash_flatMap_eq (env : PolyEnv F) (cs : ConstraintSystem F) (r x : F)
    (te : Array (Trash.Eval F)) (t : Fin cs.trashcans.size → F[X])
    (hts : te.size = cs.trashcans.size)
    (hte : ∀ (i : ℕ) (h1 : i < te.size) (h2 : i < cs.trashcans.size),
      te[i].trashEval = (t ⟨i, h2⟩).eval x) :
    (te.toList.zip cs.trashcans.toList).flatMap (fun pr => [trashValue env r x pr]) =
      (trashIdentities env cs r t).map (eval x) := by
  -- Lengths, then entry by entry.
  rw [flatMap_singleton_eq_map]
  apply List.ext_getElem
  · simp [trashIdentities, hts]
  · intro i h1 h2
    have hi : i < cs.trashcans.size := by simpa [trashIdentities] using h2
    simp only [List.getElem_map, List.getElem_zip, Array.getElem_toList, trashIdentities,
      List.getElem_ofFn, trashValue]
    rw [hte i (hts ▸ hi) hi]
    simp [trashIdentity]

/-! ### The whole list -/

/-- **This layer's entries for one proof**: the gate entries, then the permutation, lookup and
    trash identities at `x`, untagged. -/
noncomputable def identityEntries (env : PolyEnv F) (cs : ConstraintSystem F) (x : F)
    (perm lookup : List F[X]) (r : F) (t : Fin cs.trashcans.size → F[X]) : List (Option ℕ × F) :=
  gateEntries env cs x ++
    ((perm ++ lookup ++ trashIdentities env cs r t).map (eval x)).map
      fun v => ((none : Option ℕ), v)

/-- **This layer's entries are its identities at `x`**: the list
    `gateIdentities ++ perm ++ lookup ++ trashIdentities` of `vanishing_layer_sound`.
    Proof: `gateEntries_true` and `entriesTrue_none`, joined by `List.rel_append`. -/
theorem identityEntries_true (env : PolyEnv F) (cs : ConstraintSystem F) (x : F)
    (perm lookup : List F[X]) (r : F) (t : Fin cs.trashcans.size → F[X]) :
    EntriesTrue (fun s => (env.fixed s).eval x) x (identityEntries env cs x perm lookup r t)
      (gateIdentities env cs ++ perm ++ lookup ++ trashIdentities env cs r t) := by
  -- Gates, then the untagged rest.
  unfold identityEntries
  rw [show gateIdentities env cs ++ perm ++ lookup ++ trashIdentities env cs r t =
    gateIdentities env cs ++ (perm ++ lookup ++ trashIdentities env cs r t) by simp]
  exact List.rel_append (gateEntries_true env cs x) (entriesTrue_none _ x _)

/-- **`partiallyEvaluateIdentities` for one proof, step after step.**
    * In words: for one proof, with the Lagrange triple `tri`, the Reference's function is the
      sequence gates (`refGates`), permutation, cutting of the lookups, lookups, trash, and the
      four lists in order.
    * Hypotheses: `ht`, the triple.
    * Does not say: that any step succeeds.
    * Proof: the main package's `identities_run` (`Proofs/Algebra/Stages/QuotientV/
      Identities.lean`), copied for `partiallyEvaluateIdentities` itself: unfold, the zip of five
      one-element arrays has one element, `rfl`. -/
theorem partiallyEvaluateIdentities_run {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type} (delta : Fr p)
    (vk : VerifyingKey (Fr p) G₁) (fe ae ie ch sigma : Array (Fr p))
    (sets : Array (Permutation.SetEvaluated (Fr p))) (lks : Array (Logup.Evals (Fr p)))
    (te : Array (Trash.Eval (Fr p))) (x xn β γ θ r : Fr p) (tri : LagrangeTriple (Fr p))
    (ht : lagrangeTriple vk x xn = .ok tri) :
    partiallyEvaluateIdentities delta vk fe #[ie] #[ae] #[sets] #[lks] #[te] ⟨sigma⟩ x xn β γ θ r
        ch = (do
      let gs ← Midfall.Proofs.Quotient.refGates (Expression.verifierCallbacks ae fe ie ch)
        vk.cs.gates
      let ps ← Permutation.expressions vk.cs vk.csDegree sets ⟨sigma⟩ ae fe ie tri.l0 tri.lLast
        tri.lBlind β γ x delta
      let Cs ← mapExceptArray (fun l => l.chunkByDegree vk.csDegree) vk.cs.lookups
      let ls ← (lks.toList.zip Cs.toList).foldlM (init := #[]) fun acc pair => do
        let es ← Logup.expressions pair.1 tri.l0 tri.lLast tri.lBlind θ β pair.2 ae fe ie ch
        pure (acc ++ (es.map fun e => ((none : Option ℕ), e)))
      let ts ← (te.toList.zip vk.cs.trashcans.toList).foldlM (init := #[]) fun acc pair => do
        let es ← Trash.expressions pair.1 pair.2 r ae fe ie ch
        pure (acc ++ (es.map fun e => ((none : Option ℕ), e)))
      pure (#[] ++ (gs ++ (ps.map fun e => (none, e)) ++ ls ++ ts))) := by
  -- As `identities_run`.
  unfold partiallyEvaluateIdentities
  rw [ht]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil, bind_assoc,
    pure_bind]
  rfl

/-- **The verifier's flat list at `x` is this layer's list at `x`** (chapter B §8, item B4.6).
    * In words: for one proof, if the Lagrange triple exists, the evaluation arrays are true for
      the erased environment, the gate polynomials and the trash arguments are readable and the
      trash arguments query no simple selector, the trash values read are `t_i(x)`, and the
      permutation and lookup steps return the values at `x` of polynomials `perm` and `lookup`,
      then `partiallyEvaluateIdentities` returns exactly `identityEntries`, which are true for
      `gateIdentities ++ perm ++ lookup ++ trashIdentities` (`identityEntries_true`).
    * Hypotheses: `ht` (`lagrangeTriple_eq_basis`); `hE` (`evalsTrue_eraseSimple`); `hgate`,
      `htrash` (`KeyOf.queries`, `KeyOf.selectors`); `hts`, `hte` (layer E: the trash
      openings); `hperm` (layer C, `Permutation.expressions_eq_eval`); `hchunk`, `hlk`,
      `hlookup` (layer D's bridge).
    * Does not say: that these hypotheses follow from acceptance (layers A, C, D, E).
    * Proof: `partiallyEvaluateIdentities_run`; the gates by `refGates_eq_gateEntries`; the
      permutation and the cutting by hypothesis; the two folds by `foldlM_append_ok`, the lookups
      with `hlk`, the trash arguments with `trash_expressions_eq_erase`; then the concatenation
      (`List.map_flatMap`, `hlookup`, `trash_flatMap_eq`). -/
theorem partiallyEvaluateIdentities_eq {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (vk : VerifyingKey (Fr p) G₁) (env : PolyEnv (Fr p)) (delta : Fr p)
    (fe ae ie ch sigma : Array (Fr p)) (sets : Array (Permutation.SetEvaluated (Fr p)))
    (lks : Array (Logup.Evals (Fr p))) (te : Array (Trash.Eval (Fr p))) (x xn β γ θ r : Fr p)
    (tri : LagrangeTriple (Fr p)) (ht : lagrangeTriple vk x xn = .ok tri)
    (hE : EvalsTrue (env.eraseSimple vk.cs) vk.cs x ae fe ie ch)
    (hgate : ∀ g ∈ vk.cs.gates.toList, ∀ P ∈ g.polys.toList, P.readable vk.cs = true)
    (htrash : ∀ τ ∈ vk.cs.trashcans,
      (τ.selector.readable vk.cs = true ∧ ∀ c ∈ τ.constraintExpressions, c.readable vk.cs = true) ∧
      (noSimple vk.cs τ.selector = true ∧ ∀ c ∈ τ.constraintExpressions, noSimple vk.cs c = true))
    (t : Fin vk.cs.trashcans.size → (Fr p)[X]) (hts : te.size = vk.cs.trashcans.size)
    (hte : ∀ (i : ℕ) (h1 : i < te.size) (h2 : i < vk.cs.trashcans.size),
      te[i].trashEval = (t ⟨i, h2⟩).eval x)
    (perm lookup : List (Fr p)[X])
    (hperm : Permutation.expressions vk.cs vk.csDegree sets ⟨sigma⟩ ae fe ie tri.l0 tri.lLast
      tri.lBlind β γ x delta = .ok (perm.map (eval x)).toArray)
    (Cs : Array (LogupChunkedArgument (Fr p)))
    (hchunk : mapExceptArray (fun l => l.chunkByDegree vk.csDegree) vk.cs.lookups = .ok Cs)
    (gl : Logup.Evals (Fr p) × LogupChunkedArgument (Fr p) → List (Fr p))
    (hlk : ∀ l ∈ lks.toList.zip Cs.toList,
      Logup.expressions l.1 tri.l0 tri.lLast tri.lBlind θ β l.2 ae fe ie ch = .ok (gl l).toArray)
    (hlookup : (lks.toList.zip Cs.toList).flatMap gl = lookup.map (eval x)) :
    partiallyEvaluateIdentities delta vk fe #[ie] #[ae] #[sets] #[lks] #[te] ⟨sigma⟩ x xn β γ θ r
        ch = .ok (identityEntries env vk.cs x perm lookup r t).toArray := by
  -- 1. The steps (`partiallyEvaluateIdentities_run`), the gates, the permutation, the cutting.
  -- 2. The lookup fold and the trash fold. 3. The concatenation.
  -- Step 1.
  rw [partiallyEvaluateIdentities_run delta vk fe ae ie ch sigma sets lks te x xn β γ θ r tri ht,
    refGates_eq_gateEntries env vk.cs x ae fe ie ch hE hgate, hperm, hchunk]
  -- Step 2.
  have hl := foldlM_append_ok (fun acc pair => do
      let es ← Logup.expressions pair.1 tri.l0 tri.lLast tri.lBlind θ β pair.2 ae fe ie ch
      pure (acc ++ (es.map fun e => ((none : Option ℕ), e))))
    (fun l => (gl l).map fun e => ((none : Option ℕ), e)) (lks.toList.zip Cs.toList)
    (fun acc l hl => by simp [hlk l hl, bind, Except.bind, pure, Except.pure]) #[]
  have htr := foldlM_append_ok (fun acc pair => do
      let es ← Trash.expressions pair.1 pair.2 r ae fe ie ch
      pure (acc ++ (es.map fun e => ((none : Option ℕ), e))))
    (fun pr => [((none : Option ℕ), trashValue env r x pr)]) (te.toList.zip vk.cs.trashcans.toList)
    (fun acc pr hpr => by
      have hτ : pr.2 ∈ vk.cs.trashcans := by simpa using (List.of_mem_zip hpr).2
      simp [trash_expressions_eq_erase env vk.cs pr.2 r x pr.1 ae fe ie ch hE (htrash _ hτ).1
        (htrash _ hτ).2, bind, Except.bind, pure, Except.pure, trashValue]) #[]
  simp only [bind, Except.bind] at hl htr ⊢
  rw [hl, htr]
  simp only [pure, Except.pure, Except.ok.injEq]
  -- Step 3.
  have h3 := trash_flatMap_eq env vk.cs r x te t hts hte
  have e1 : (lks.toList.zip Cs.toList).flatMap (fun l => (gl l).map fun e => ((none : Option ℕ), e))
      = (lookup.map (eval x)).map fun e => ((none : Option ℕ), e) := by
    rw [← hlookup, List.map_flatMap]
  have e2 : (te.toList.zip vk.cs.trashcans.toList).flatMap
      (fun pr => [((none : Option ℕ), trashValue env r x pr)])
      = ((trashIdentities env vk.cs r t).map (eval x)).map fun e => ((none : Option ℕ), e) := by
    rw [← h3, List.map_flatMap]
    rfl
  rw [e1, e2]
  unfold identityEntries
  apply Array.toList_inj.1
  simp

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
