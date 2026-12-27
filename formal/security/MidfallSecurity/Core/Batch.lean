import MidfallSecurity.Core.Count
import MidfallSecurity.Core.Sampler
import Midfall.Reference.Exec.Arith
import Midfall.Reference.Exec.Features
import Mathlib.Data.Set.Card

/-!
# Core.Batch: the batching weights and `batchErr` (CRUDE)

## What this file is
SECURITY-SPEC §5.3: `batchWeights` from the Reference's own `powers` / `truncatedPowers`, and
`batchErr`, the largest number of challenges that send one non-zero error vector to zero, as a
defined number (decision S5).

## What it is for
The counts of the `x1` and `x4` rounds (layer E).

## Where it sits
Imports `Core/Count.lean`, `Core/Sampler.lean` (the fibre of the cut, for `batchErr_two`) and the
Reference's `Arith`, `Features`. Examples at a small prime are in `Core/Examples.lean`.

## The main declarations
`batchWeights`, `batchErr`, `batchErr_powers`, `batchErr_two`, `ncard_le_batchErr` (how a layer
consumes the number), and the facts about the Reference's lists of powers they use:
`powers_go_eq`, `powers_getD`, `truncatedPowers_two`, `truncate_one_255`.

## How to read it
`batchErr F fc n` is a number, never a hypothesis: no theorem can be vacuous because of it.
`ncard_le_batchErr` bounds one error vector's bad set by it; `batchErr_powers` and `batchErr_two`
bound it.

## What it does not do
No bound for three or more truncated terms (open, SPEC §10.1).
-/

set_option autoImplicit false

open Midfall.Halo2

namespace Midfall.Security

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- The weights with which the opening batches `n` claims under challenge `c`: the powers of `c`,
    each cut by `truncate fc.numBits` when the feature is on (`Exec/Kzg/MultiOpen.lean:186`). -/
def batchWeights (F : Features) (fc : FieldConsts (Fr p)) (c : Fr p) (n : ℕ) : Array (Fr p) :=
  if F.truncatedChallenges then (truncatedPowers fc.numBits c n).toArray
  else (powers c n).toArray

/-- The largest number of challenges that send one non-zero vector of errors to zero (S5). -/
noncomputable def batchErr (F : Features) (fc : FieldConsts (Fr p)) (n : ℕ) : ℕ :=
  ⨆ e : {e : Fin n → Fr p // e ≠ 0},
    Set.ncard {c : Fr p | ∑ j : Fin n, (batchWeights F fc c n).getD j 0 * e.1 j = 0}

/-! ### The Reference's powers, by index -/

/-- The Reference's `powers.go c n a` lists `a * c ^ i` for `i < n`. Used by `powers_getD`. -/
theorem powers_go_eq (c : Fr p) : ∀ (n : ℕ) (a : Fr p),
    powers.go c n a = (List.range n).map fun i => a * c ^ i
  | 0, a => by rw [powers.go]; rfl
  | n + 1, a => by
      -- Unfold one step; the tail is the induction hypothesis at `c * a`, re-indexed.
      rw [powers.go, powers_go_eq c n, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ _ (by simp) (List.map_congr_left fun i _ => ?_)
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      ring

/-- Entry `j < n` of the Reference's `powers c n` is `c ^ j`. Used by `batchErr_powers`. -/
theorem powers_getD (c : Fr p) (n j : ℕ) (hj : j < n) : (powers c n).toArray.getD j 0 = c ^ j := by
  -- `powers_go_eq` at `a = 1`, then read entry `j` of the mapped range.
  rw [powers, powers_go_eq]
  simp [Array.getD_eq_getD_getElem?, hj]

/-- The two truncated weights: `truncate 1` and `truncate c`. Used by `batchErr_two`. -/
theorem truncatedPowers_two (numBits : ℕ) (c : Fr p) :
    (truncatedPowers numBits c 2).toArray.getD 0 0 = truncate numBits 1 ∧
      (truncatedPowers numBits c 2).toArray.getD 1 0 = truncate numBits c := by
  -- `powers c 2 = [1, c]` (`powers_go_eq`), mapped by the cut.
  have hp2 : powers c 2 = [1, c] := by
    rw [powers, powers_go_eq, show List.range 2 = [0, 1] from rfl]
    simp
  simp [truncatedPowers, hp2]

/-- The cut keeps `1` at the deployed width: `truncate 255 1 = 1`. Used by `batchErr_two`. -/
theorem truncate_one_255 : truncate 255 (1 : Fr p) = 1 := by
  -- `truncate_eq_mod`: `1 % 2 ^ 128 = 1`.
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  rw [truncate_eq_mod, ZMod.val_one, Nat.mod_eq_of_lt (Nat.one_lt_pow (by decide) (by decide)),
    Nat.cast_one]

/-- **Untruncated weights: at most `n - 1` bad challenges.**

    * In words: when truncation is off, no non-zero vector of `n` errors is sent to zero by more
      than `n - 1` challenges, so `batchErr` is at most `n - 1`.
    * Hypotheses: `h`, the profile does not truncate challenges.
    * Does not say: anything about truncated weights (`batchErr_two` for two of them).
    * Proof: the weights are `c ^ j` (`powers_getD`), so `atMost_sum_mul_pow`; then `ciSup_le'`. -/
theorem batchErr_powers (F : Features) (fc : FieldConsts (Fr p)) (n : ℕ)
    (h : F.truncatedChallenges = false) : batchErr F fc n ≤ n - 1 := by
  -- Strategy.
  -- 1. `ciSup_le'`: bound the set of each non-zero error vector `e` separately (in `ℕ` no
  --    non-emptiness is needed, so `n = 0` is covered).
  -- 2. `n = 0`: no vector on `Fin 0` is non-zero.
  -- 3. `n = m + 1`: with truncation off, weight `j` is `c ^ j` (`powers_getD`), so the set is
  --    the root set of `∑ j, e j * c ^ j`, of at most `m` elements (`atMost_sum_mul_pow`), and
  --    `atMost_iff_ncard` turns that into the `ncard` bound.
  refine ciSup_le' fun e => ?_
  obtain ⟨e, he⟩ := e
  cases n with
  | zero => exact absurd (funext fun j => j.elim0) he
  | succ m =>
      have hset : {c : Fr p | ∑ j : Fin (m + 1), (batchWeights F fc c (m + 1)).getD j 0 * e j = 0}
          = {c : Fr p | ∑ j : Fin (m + 1), e j * c ^ (j : ℕ) = 0} := by
        ext c
        have hw : ∀ j : Fin (m + 1),
            (batchWeights F fc c (m + 1)).getD j 0 * e j = e j * c ^ (j : ℕ) := fun j => by
          simp only [batchWeights, h, Bool.false_eq_true, ite_false]
          rw [powers_getD c (m + 1) j j.2, mul_comm]
        simp only [Set.mem_ofPred_eq, hw]
      have hA := atMost_sum_mul_pow he
      rw [Nat.add_sub_cancel]
      rw [hset]
      exact (atMost_iff_ncard hA.finite).1 hA

/-- **Two truncated terms: at most `⌈p / 2^128⌉` bad challenges** (research 11 §6c), at the
    deployed `numBits = 255`.

    * In words: with truncation on and two claims, no non-zero pair of errors is sent to zero by
      more than `⌈p / 2^128⌉` challenges.
    * Hypotheses: `h`, truncation is on; `hb`, the field has 255 bits (the cut keeps 16 bytes).
    * Does not say: anything for three or more truncated terms (SPEC §10.1).
    * Proof: `w₀ = truncate 1 = 1`, so `e₀ + e₁·truncate c = 0` fixes `truncate c` when `e₁ ≠ 0`
      and never holds when `e₁ = 0`; `card_truncate_fibre_le`. -/
theorem batchErr_two (F : Features) (fc : FieldConsts (Fr p))
    (h : F.truncatedChallenges = true) (hb : fc.numBits = 255) :
    batchErr F fc 2 ≤ (p + 2 ^ 128 - 1) / 2 ^ 128 := by
  -- Strategy.
  -- 1. `ciSup_le'`: bound the set of each non-zero `e = (e₀, e₁)` separately.
  -- 2. The weights are `truncate 255 1 = 1` and `truncate 255 c` (`truncatedPowers_two`), so the
  --    condition is `e₀ + truncate 255 c * e₁ = 0`.
  -- 3. If `e₁ = 0`, then `e₀ ≠ 0` and the condition never holds: the set is empty.
  -- 4. If `e₁ ≠ 0`, the condition fixes `truncate 255 c = -e₀ / e₁`: the set lies in one fibre of
  --    the cut, of at most `truncMult p 255 = ⌈p / 2^128⌉` elements (`card_truncate_fibre_le`,
  --    16 bytes kept).
  refine ciSup_le' fun e => ?_
  obtain ⟨e, he⟩ := e
  -- Step 2.
  have hset : {c : Fr p | ∑ j : Fin 2, (batchWeights F fc c 2).getD j 0 * e j = 0} =
      {c : Fr p | e 0 + truncate 255 c * e 1 = 0} := by
    ext c
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, batchWeights, h, ite_true, hb, Fin.val_zero,
      Fin.val_one, (truncatedPowers_two 255 c).1, (truncatedPowers_two 255 c).2, truncate_one_255,
      one_mul]
  rw [hset]
  by_cases he1 : e 1 = 0
  · -- Step 3.
    have he0 : e 0 ≠ 0 := by
      intro he0
      apply he
      funext j
      fin_cases j
      · exact he0
      · exact he1
    have hempty : {c : Fr p | e 0 + truncate 255 c * e 1 = 0} = ∅ := by
      ext c
      simp [he1, he0]
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _
  · -- Step 4.
    have hA : AtMost {x : Fr p | truncate 255 x = -e 0 / e 1} ((p + 2 ^ 128 - 1) / 2 ^ 128) := by
      have h16 := card_truncate_fibre_le (p := p) 255 (-e 0 / e 1)
      have htm : truncMult p 255 = (p + 2 ^ 128 - 1) / 2 ^ 128 := by
        unfold truncMult
        dsimp only
        rw [show min (divCeil (divCeil 255 8) 2) 32 = 16 by decide]
      rwa [htm] at h16
    have hsub : {c : Fr p | e 0 + truncate 255 c * e 1 = 0} ⊆
        {x : Fr p | truncate 255 x = -e 0 / e 1} := by
      intro c hc
      simp only [Set.mem_ofPred_eq] at hc ⊢
      rw [eq_div_iff he1]
      linear_combination hc
    have hB := hA.mono hsub le_rfl
    exact (atMost_iff_ncard hB.finite).1 hB

/-- **A non-zero error vector has at most `batchErr` bad challenges.**

    * In words: `batchErr` bounds each of the sets it is the supremum of. This is how a layer
      consumes `batchErr`: one error vector, one count.
    * Hypotheses: `he`, the vector is not zero (the zero vector is sent to zero by every
      challenge, and is not in the supremum).
    * Does not say: that the bound is small (`batchErr_powers`, `batchErr_two` say so).
    * Proof: `le_ciSup` at `⟨e, he⟩`; the family is bounded by `p`, since every set is a set of
      field elements (`Set.ncard_le_card`-style: a subset of the finite type). -/
theorem ncard_le_batchErr (F : Features) (fc : FieldConsts (Fr p)) (n : ℕ)
    (e : Fin n → Fr p) (he : e ≠ 0) :
    Set.ncard {c : Fr p | ∑ j : Fin n, (batchWeights F fc c n).getD j 0 * e j = 0}
      ≤ batchErr F fc n := by
  -- The range is bounded above by `Nat.card (Fr p)`: every set is a subset of `univ`.
  refine le_ciSup (f := fun e : {e : Fin n → Fr p // e ≠ 0} =>
    Set.ncard {c : Fr p | ∑ j : Fin n, (batchWeights F fc c n).getD j 0 * e.1 j = 0})
    ⟨Nat.card (Fr p), ?_⟩ ⟨e, he⟩
  rintro _ ⟨e', rfl⟩
  rw [← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _)

end Midfall.Security
