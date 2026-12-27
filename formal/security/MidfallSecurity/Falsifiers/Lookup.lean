import MidfallSecurity.Piop.Logup.Sound

/-!
# Falsifiers.Lookup: the boolean lookup selector and the characteristic bound (SPEC §8 V3)

## What this file is
Falsifiers for the two hypotheses of layer D's count `atMost_badBetaVals` (and through it of
`KeyOf.boolean` and `KeyOf.char`):

* **Boolean selector** (`hbool`, `KeyOf.boolean`, SPEC §10.4). Layer D's
  `selector_counterexample` shows, over `ZMod 11`, a violated lookup (selectors `1, -1` on two
  rows, input `3`, table `1`) whose row identities hold at every `β` that is no pole. Here
  `selector_falsifier_count` turns it into the negation of the conclusion of
  `atMost_badBetaVals`: the characteristic hypothesis holds (`2 · 1 < 11`), the selector is not
  boolean, and the bad set has at least nine elements, against the bound `2 · (2 + 2) - 1 = 7`.
* **Characteristic bound** (`hchar`, `KeyOf.char`: `usable · K < p`). Over `ZMod 5`, five usable
  rows, one input per row, every selector `1` (boolean), input `3`, table `1`, multiplicities
  `0`: `u · K = 5 = p`. The five fractions `1 / (3 + β)` sum to `5 / (3 + β) = 0`, so the row
  identities hold at every `β ≠ 2` (`char_rowIdentities`) while the lookup fails: every `β` but
  the one pole is bad (`char_every_beta_bad`, `char_badBeta_count`). The weighted relation holds
  and the relation does not (`char_weighted_not_values`), which is the negation of
  `valuesSatisfied_of_weighted` with `hchar` dropped.

Over a prime field the count `atMost_badBetaVals` itself stays true without `hchar`
(`atMost_badBetaVals_zmod`): its bound `2(uK + u) - 1` is then at least `p`. So dropping the
characteristic bound does not make the count false over `Fr p`; it makes it empty, and the
example shows the emptiness is real: no challenge but the pole rejects. What becomes false is
`valuesSatisfied_of_weighted` and any statement that bounds the bad set below `p - 1`.

## What it is for
SPEC §8 rule V3 (mandatory falsifiers "boolean lookup selector", "the characteristic bound");
chapter `docs/security/V3-falsifiers.md`.

## Where it sits
Imports layer D's `Sound.lean`. Imported by nothing; the main session adds it to the root module.

## How to read it
Each theorem names the hypothesis it drops and the conclusion that fails.

## What it does not do
No Core circuit, no run of the verifier (chapter §3).
-/

set_option autoImplicit false

namespace Midfall.Security.Falsifiers

open Finset
open Midfall.Security.Logup (RowIdentities ValuesSatisfied WeightedSatisfied badBetaVals
  CountsInject chunkSet)

/-! ## 1. The boolean selector -/

section Boolean

/-- `11` is prime, so that `ZMod 11` is a field. -/
local instance fact_prime_eleven_lookup : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The selectors of `Logup.selector_counterexample`: `1` on row 0, `-1` elsewhere. -/
def boolSel : ℕ → ZMod 11 := fun i => if i = 0 then 1 else -1

/-- **The data of `selector_counterexample` meet every hypothesis of `atMost_badBetaVals` but
    `hbool`**: `u = 2 < n = 3`, the characteristic hypothesis `CountsInject (ZMod 11) (2 · 1)`
    holds, and the selector on row 1 is `-1`, neither `0` nor `1`.
    Proof: `CountsInject.of_lt` (`2 < 11`); `decide` for row 1. -/
theorem bool_hypotheses :
    2 < 3 ∧ CountsInject (ZMod 11) (2 * Fintype.card (Fin 1)) ∧
      ¬ (∀ i < 2, boolSel i = 0 ∨ boolSel i = 1) := by
  -- The characteristic hypothesis from `11 > 2`; row 1 reads `-1 = 10`.
  refine ⟨by decide, CountsInject.of_lt 11 (by decide), fun h => ?_⟩
  have h1 := h 1 (by decide)
  exact absurd h1 (by decide)

/-- **Falsifier of `atMost_badBetaVals` without a boolean selector.**
    * In words: with every hypothesis of `atMost_badBetaVals` but `hbool` (`bool_hypotheses`),
      its conclusion fails: the bad set of `β` has at least the nine non-poles of `ZMod 11`
      (all but `-3 = 8` and `-1 = 10`), more than the bound `2 · (2 · 1 + 2) - 1 = 7`.
    * Hypotheses: none.
    * Does not say: anything about a Core circuit (the rows are given).
    * Proof: `Logup.selector_counterexample` puts each of the nine in the set; a set holding nine
      elements has extended count at least 9. -/
theorem selector_falsifier_count :
    ¬ AtMost (badBetaVals 2 3 (fun _ : Fin 1 => (0 : Fin 1)) boolSel
      (fun _ (_ : Fin 1) => (3 : ZMod 11)) (fun _ => 1) (fun _ => 0))
      (2 * (2 * Fintype.card (Fin 1) + 2) - 1) := by
  -- Strategy: as in the docstring.
  intro hA
  have hsub : ((({0, 1, 2, 3, 4, 5, 6, 7, 9} : Finset (ZMod 11))) : Set (ZMod 11)) ⊆
      badBetaVals 2 3 (fun _ : Fin 1 => (0 : Fin 1)) boolSel (fun _ (_ : Fin 1) => (3 : ZMod 11))
        (fun _ => 1) (fun _ => 0) := by
    intro β hβ
    have h3 : β + 3 ≠ 0 := by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hβ
      rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h1 : β + 1 ≠ 0 := by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hβ
      rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨hv, h, Z, hrow⟩ := Logup.selector_counterexample β h3 h1
    exact ⟨hv, h, Z, hrow⟩
  have hle := (Set.encard_le_encard hsub).trans hA
  rw [Set.encard_coe_eq_coe_finsetCard] at hle
  have hc : ({0, 1, 2, 3, 4, 5, 6, 7, 9} : Finset (ZMod 11)).card = 9 := by decide
  rw [hc] at hle
  exact absurd (Nat.cast_le.1 hle) (by decide)

end Boolean

/-! ## 2. The characteristic bound -/

section Char

/-- `5` is prime, so that `ZMod 5` is a field. -/
local instance fact_prime_five_lookup : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Every selector is `1` (boolean). -/
def charSel : ℕ → ZMod 5 := fun _ => 1

/-- The one input of every row is `3`. -/
def charIn : ℕ → Fin 1 → ZMod 5 := fun _ _ => 3

/-- The table is `1` on every row. -/
def charTable : ℕ → ZMod 5 := fun _ => 1

/-- No multiplicity. -/
def charMult : ℕ → ZMod 5 := fun _ => 0

/-- One chunk. -/
def charChunk : Fin 1 → Fin 1 := fun _ => 0

/-- **Every hypothesis of `atMost_badBetaVals` but `hchar`**: `u = 5 < n = 6`, the selector is
    boolean, and `CountsInject (ZMod 5) (5 · 1)` fails because `5 = 0` in `ZMod 5`; that is,
    `usable · K < p` (`KeyOf.char`) fails: `5 · 1 = 5`.
    Proof: `decide`; `k = 5` in `CountsInject`. -/
theorem char_hypotheses :
    5 < 6 ∧ (∀ i < 5, charSel i = 0 ∨ charSel i = 1) ∧
      ¬ CountsInject (ZMod 5) (5 * Fintype.card (Fin 1)) ∧ ¬ (5 * Fintype.card (Fin 1) < 5) := by
  -- The count `5` is zero in `ZMod 5`.
  refine ⟨by decide, fun i _ => Or.inr rfl, fun h => ?_, by decide⟩
  exact h 5 (by decide) (by decide) (by decide)

/-- **The weighted relation holds and the relation does not.**
    * In words: the input `3` is not in the table; its weight is the sum of the five selectors,
      `5 = 0`, so the weighted relation (which LogUp proves with no hypothesis,
      `atMost_badBetaWeighted`) holds, while the relation fails on row 0. This is the negation
      of `valuesSatisfied_of_weighted` with `hchar` dropped (its `hbool` holds,
      `char_hypotheses`).
    * Proof: for each `v`, the weight is `5 = 0` (if `v = 3`) or an empty sum; row 0 has
      `3 ≠ 1`. -/
theorem char_weighted_not_values :
    WeightedSatisfied 5 charSel charIn charTable ∧ ¬ ValuesSatisfied 5 charSel charIn charTable := by
  -- Strategy: as in the docstring; the weight is decided for each of the five `v`.
  refine ⟨fun v _ => ?_, fun h => ?_⟩
  · revert v
    decide
  · obtain ⟨i', _, he⟩ := h 0 (by decide) rfl 0
    have he' : (3 : ZMod 5) = 1 := he
    exact absurd he' (by decide)

/-- **The row identities hold at every `β ≠ -3`.**
    * In words: with the helper `h = 1 / (3 + β)` on every row and the running sum
      `Z_i = i / (3 + β)`, the boundary `Z_5 = 5 / (3 + β) = 0` holds because `5 = 0`.
    * Hypotheses: `hβ`, `β` is not the pole of the input.
    * Proof: the helper by `inv_mul_cancel₀`; the accumulator step is `h - 1 · h = 0`. -/
theorem char_rowIdentities (β : ZMod 5) (hβ : (3 : ZMod 5) + β ≠ 0) :
    ∃ (h : Fin 1 → ℕ → ZMod 5) (Z : ℕ → ZMod 5),
      RowIdentities 5 6 charChunk charSel charIn charTable charMult β h Z := by
  -- Strategy: as in the docstring.
  have hc : ∀ c : Fin 1, chunkSet charChunk c = {0} := by decide
  have h5 : ((5 : ℕ) : ZMod 5) = 0 := by decide
  refine ⟨fun _ _ => (3 + β)⁻¹, fun i => (i : ZMod 5) * (3 + β)⁻¹, by simp, ?_, ?_, ?_⟩
  · show ((5 : ℕ) : ZMod 5) * (3 + β)⁻¹ = 0
    rw [h5, zero_mul]
  · intro c i _
    rw [hc c]
    simp [charIn, inv_mul_cancel₀ hβ]
  · intro i _
    simp only [charSel, charTable, charMult, Fin.sum_univ_one, Nat.cast_add, Nat.cast_one]
    ring

/-- **Every `β` but the pole `2` is bad.** Proof: the lookup fails
    (`char_weighted_not_values`) and the row identities hold (`char_rowIdentities`). -/
theorem char_every_beta_bad (β : ZMod 5) (hβ : β ≠ 2) :
    β ∈ badBetaVals 5 6 charChunk charSel charIn charTable charMult := by
  -- `3 + β = 0` only at `β = 2`.
  have h3 : (3 : ZMod 5) + β ≠ 0 := by
    intro h
    have hb : β = -3 := by linear_combination h
    exact hβ (hb.trans (by decide))
  exact ⟨char_weighted_not_values.2, char_rowIdentities β h3⟩

/-- **The bad set has four of the five elements of `ZMod 5`.**
    * In words: without the characteristic bound, no count of bad `β` below `p - 1 = 4` holds;
      here `3` fails. (The bound of `atMost_badBetaVals`, `2 · (5 + 5) - 1 = 19`, is above `p`,
      so that theorem stays true and says nothing: `atMost_badBetaVals_zmod`.)
    * Proof: `char_every_beta_bad` at `0, 1, 3, 4`; a set holding four elements has extended
      count at least 4. -/
theorem char_badBeta_count :
    ¬ AtMost (badBetaVals 5 6 charChunk charSel charIn charTable charMult) 3 := by
  -- Strategy: as in the docstring.
  intro hA
  have hsub : ((({0, 1, 3, 4} : Finset (ZMod 5))) : Set (ZMod 5)) ⊆
      badBetaVals 5 6 charChunk charSel charIn charTable charMult := by
    intro β hβ
    refine char_every_beta_bad β ?_
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hβ
    rcases hβ with rfl | rfl | rfl | rfl <;> decide
  have hle := (Set.encard_le_encard hsub).trans hA
  rw [Set.encard_coe_eq_coe_finsetCard] at hle
  have hc : ({0, 1, 3, 4} : Finset (ZMod 5)).card = 4 := by decide
  rw [hc] at hle
  exact absurd (Nat.cast_le.1 hle) (by decide)

end Char

end Midfall.Security.Falsifiers
