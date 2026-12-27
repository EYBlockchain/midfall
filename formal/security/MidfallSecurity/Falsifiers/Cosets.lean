import MidfallSecurity.Piop.Permutation.Count
import MidfallSecurity.Core.Relation
import MidfallSecurity.Core.Key

/-!
# Falsifiers.Cosets: coset disjointness cannot be dropped (SPEC §8 V3)

## What this file is
Two falsifiers for the hypothesis "the cosets `δ^i · H` are disjoint" (`PermutationOk.cosets` of
Core, `LabelsOk.cosets` of layer C), one at each level where it is used.

* **Layer C** (`atMost_badBeta`). Over `ZMod 5`, with `n = 2` rows (`ω = 4 = -1`), two columns,
  two usable rows and `δ = 4 = ω` (so `δ^2 = 1`: the coset `δH` is `H` itself), every field of
  `LabelsOk` holds except `cosets`. The labels of cells `(0, 0)` and `(1, 1)` are then both `1`.
  The key's permutation swaps those two cells and one copy constraint joins them; a table puts
  `1` on `(0, 0)` and `0` elsewhere, so the copy constraint fails. Yet the two sides of the
  permutation identity are the same polynomial for every `β`, so every `β` is bad: the set of
  `atMost_badBeta` is the whole field, five elements, against the bound `4 - 1 = 3`
  (`cosets_falsifier_count`). The grand-product identity holds at every pair `(β, γ)`
  (`cosets_products_agree`).
* **Core** (`KeyOf.perm.cosets`). Over `Fr 17`, a circuit `copyC` with two advice columns in
  the permutation argument, `δ = 1`, and `σ` swapping the columns row by row (so the copy
  constraint `(0, r) = (1, r)` on each usable row). Every field of `PermutationOk` but `cosets`
  holds (`copyC_bij`, `copyC_delta_ne_zero`, `copyC_noSelector`, `copyC_not_cosets`). With
  `δ = 1` the label of a cell is `ω^r`, whatever its column, so the sigma polynomials of `copyC`
  are those of `freeC`, the same circuit with `σ` the identity (no copy constraint):
  `copyC_keyData`. Every field of `KeyOf` other than `perm` reads the circuit through `cs`,
  `k`, `ω`, `fixed` and the sigma polynomials, so a key of one is a key of the other as far as
  those fields go. The table with `1` in column 0, row 0 and `0` elsewhere satisfies `freeC`
  and not `copyC` (`copyC_falsifier`).

## What it is for
SPEC §8 rule V3 (mandatory falsifier "coset disjointness"); chapter
`docs/security/V3-falsifiers.md`. The finding it comes from is research 02 §3 (the labels
`δ^j ω^r` must be distinct; the earlier attempt had no such hypothesis).

## Where it sits
Imports layer C's `Count.lean` (for `badBeta`, `permPoly`, `idPoly`, `LabelsOk`) and Core's
`Relation`, `Key`. Imported by nothing; the main session adds it to the root module.

## How to read it
Each theorem says which conclusion fails. Every finite fact is decided (`decide`), never by
`native_decide`.

## What it does not do
No run of the verifier: the falsifiers stop at the layer lemma (`atMost_badBeta`) and at the
key data. Lifting them to T3/T4 is discussed in the chapter (§3).
-/

set_option autoImplicit false

namespace Midfall.Security.Falsifiers

open Midfall Midfall.Halo2 Polynomial
open Midfall.Security.Permutation (Cell cellLabel LabelsOk CopySatisfied Joins badBeta permPoly
  idPoly)

/-! ## 1. Layer C: the count of bad `β` fails -/

section LayerC

/-- `5` is prime, so that `ZMod 5` is a field. -/
local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The key's permutation of the example: the swap of cells `(0, 0)` and `(1, 1)`. -/
def swapτ : Equiv.Perm (Cell 2 2) := Equiv.swap ((0, 0) : Cell 2 2) (1, 1)

/-- The one copy constraint of the example: cell `(0, 0)` equals cell `(1, 1)`. -/
def copyE : List (Cell 2 2 × Cell 2 2) := [((0, 0), (1, 1))]

/-- The table of the example: `1` on cell `(0, 0)`, `0` elsewhere. It breaks the copy
    constraint. -/
def badTable : Cell 2 2 → ZMod 5 := fun c => if c = (0, 0) then 1 else 0

/-- The labels with `δ = ω = 4` (`= -1`): `δ^j · ω^r = 4^(j + r)`. -/
def collidingLabel : Cell 2 2 → ZMod 5 := cellLabel (4 : ZMod 5) 4

/-- **Three of the four fields of `LabelsOk` hold, `cosets` does not.**
    * In words: over `ZMod 5`, `ω = 4` has order exactly 2, the two usable rows are rows of the
      domain, `δ = 4` is not zero; but `δ^(1·2) = 16 = 1`, so `δH = H` and `LabelsOk` fails.
    * Hypotheses: none.
    * Does not say: anything about other values of `δ` (`labelsOk_zmod5` has `δ = 2`, which works).
    * Proof: `IsPrimitiveRoot.mk_of_lt` with the one exponent `1` to rule out; the rest by
      `decide`. -/
theorem collidingLabel_only_cosets_fails :
    IsPrimitiveRoot (4 : ZMod 5) 2 ∧ 2 ≤ 2 ∧ (4 : ZMod 5) ≠ 0 ∧ (4 : ZMod 5) ^ (1 * 2) = 1 ∧
      ¬ LabelsOk (F := ZMod 5) 2 2 2 4 4 := by
  -- Strategy: the order of `4` by `mk_of_lt` (`4 ^ 1 = 4 ≠ 1`); `cosets` at `i = 1` contradicts
  -- `4 ^ 2 = 1`.
  have hω : IsPrimitiveRoot (4 : ZMod 5) 2 := by
    refine IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide) ?_
    intro l hl0 hl2
    interval_cases l
    decide
  have hpow : (4 : ZMod 5) ^ (1 * 2) = 1 := by decide
  exact ⟨hω, le_rfl, by decide, hpow, fun h => h.cosets 1 (by decide) (by decide) hpow⟩

/-- **Two cells share a label**: `(0, 0)` and `(1, 1)` both have label `1`, so the labels are not
    injective, the hypothesis `hι` of `atMost_badBeta` fails.
    Proof: `decide` on the two labels. -/
theorem collidingLabel_not_injective : ¬ Function.Injective collidingLabel := by
  -- Two different cells with the same label.
  intro h
  have : ((0, 0) : Cell 2 2) = (1, 1) := h (by decide)
  exact absurd this (by decide)

/-- **The key's permutation keeps every label**: `label (τ c) = label c` for every cell.
    Proof: `decide` over the four cells. -/
theorem collidingLabel_swap (c : Cell 2 2) : collidingLabel (swapτ c) = collidingLabel c := by
  -- Four cells, each decided.
  revert c
  decide

/-- **The copy constraint fails, and the key's permutation joins it.**
    Proof: `decide` for the table; the swap sends `(0, 0)` to `(1, 1)` in one step. -/
theorem badTable_breaks_copy : ¬ CopySatisfied copyE badTable ∧ Joins swapτ copyE := by
  -- The constraint reads `1 = 0`; `SameCycle` with exponent `1`.
  refine ⟨?_, ?_⟩
  · intro h
    have h1 := h _ (List.mem_singleton_self _)
    exact absurd h1 (by decide)
  · intro e he
    rw [copyE, List.mem_singleton] at he
    subst he
    exact ⟨1, by simp [swapτ]⟩

/-- **The permutation identity passes at every pair of challenges.**
    * In words: for every `β, γ`, the permuted product `∏ (v c + β·ι(τ c) + γ)` equals the
      identity product `∏ (v c + β·ι c + γ)`, although the copy constraint fails.
    * Hypotheses: none.
    * Does not say: anything about a key whose labels are distinct.
    * Proof: `collidingLabel_swap`, factor by factor. -/
theorem cosets_products_agree (β γ : ZMod 5) :
    (∏ c, (badTable c + β * collidingLabel (swapτ c) + γ)) =
      ∏ c, (badTable c + β * collidingLabel c + γ) := by
  -- Each factor is unchanged by `collidingLabel_swap`.
  exact Finset.prod_congr rfl fun c _ => by rw [collidingLabel_swap]

/-- **Every `β` is bad.** The set `badBeta` of layer C is the whole field.
    Proof: the two polynomials in `γ` agree factor by factor (`collidingLabel_swap`), and the
    copy constraint fails (`badTable_breaks_copy`). -/
theorem cosets_badBeta_univ : badBeta copyE badTable collidingLabel swapτ = Set.univ := by
  -- Both conjuncts of `badBeta` hold at every `β`.
  ext β
  simp only [Set.mem_univ, iff_true]
  refine ⟨badTable_breaks_copy.1, ?_⟩
  unfold permPoly idPoly
  exact Finset.prod_congr rfl fun c _ => by rw [collidingLabel_swap]

/-- **Falsifier of `atMost_badBeta` without disjoint cosets.**
    * In words: keep every hypothesis of `atMost_badBeta` except where the labels come from:
      here they are `δ^j ω^r` with `δ ∈ H`, which meets all of `LabelsOk` but `cosets`
      (`collidingLabel_only_cosets_fails`). The key's permutation joins the copy constraint, the
      table breaks it, and the set of bad `β` has five elements, more than the bound
      `#cells - 1 = 3` of `atMost_badBeta`.
    * Hypotheses: none.
    * Does not say: that the verifier accepts on this data (no run; chapter §3).
    * Proof: `cosets_badBeta_univ`; the extended count of `univ` in `ZMod 5` is `5`. -/
theorem cosets_falsifier_count :
    Joins swapτ copyE ∧ ¬ CopySatisfied copyE badTable ∧
      ¬ AtMost (badBeta copyE badTable collidingLabel swapτ) (Fintype.card (Cell 2 2) - 1) := by
  -- Strategy: as in the docstring.
  refine ⟨badTable_breaks_copy.2, badTable_breaks_copy.1, ?_⟩
  rw [cosets_badBeta_univ, AtMost, Set.encard_univ, ENat.card_eq_coe_fintype_card, ZMod.card]
  decide

end LayerC

/-! ## 2. Core: with `δ = 1` the key does not see the copy constraint -/

section Core

/-- `17` is prime, so that `Fr 17` is a field. -/
local instance fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Two advice columns, both in the permutation argument, nothing else. Its blinding factors are
    `6`, so with `n = 8` one row is usable. -/
def copyCs : ConstraintSystem (Fr 17) :=
  { ConstraintSystem.default with
    numAdviceColumns := 2
    permutation := { columns := #[⟨0, .advice ⟨⟨0⟩⟩⟩, ⟨1, .advice ⟨⟨0⟩⟩⟩] } }

/-- **The circuit with a copy constraint**: eight rows (`ω = 2`, of order 8 in `Fr 17`), `δ = 1`
    (so the cosets `H` and `δH` coincide), `σ` swapping the two permutation columns row by row:
    the copy constraint `(0, r) = (1, r)` on each usable row. -/
def copyC : Circuit (Fr 17) where
  cs := copyCs
  k := 3
  ω := 2
  δ := 1
  fixed := fun _ _ => 0
  σ := fun c => (1 - c.1, c.2)

/-- **The same circuit with no copy constraint**: `σ` the identity. -/
def freeC : Circuit (Fr 17) := { copyC with σ := id }

/-- `copyC` has two permutation columns. -/
theorem copyC_columns : copyC.cs.permutation.columns.size = 2 := rfl

/-- `copyC` has one usable row: `8 - (6 + 1)`. Proof: the blinding factors compute to `6`. -/
theorem copyC_usable : copyC.usable = 1 := by
  -- `blindingFactors copyCs = .ok 6`, evaluated.
  decide

/-- **`PermutationOk.bij` holds for `copyC`**: the column swap is a bijection of the usable
    cells. Proof: as `CoreExamples.small_permutationOk`: `j ↦ 1 - j` is its own inverse on
    `j < 2`. -/
theorem copyC_bij : Set.BijOn copyC.σ copyC.permCells copyC.permCells := by
  -- Maps into, injective, onto (each cell is the image of its swap).
  simp only [Circuit.permCells, copyC_columns]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact ⟨show 1 - a < 2 by omega, hb⟩
  · rintro ⟨a, b⟩ ⟨ha, _⟩ ⟨a', b'⟩ ⟨ha', _⟩ h
    simp only [copyC, Prod.mk.injEq] at h ha ha' ⊢
    omega
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact ⟨(1 - a, b), ⟨show 1 - a < 2 by omega, hb⟩, by
      simp only [copyC, Prod.mk.injEq, and_true]
      omega⟩

/-- **`PermutationOk.delta_ne_zero` holds for `copyC`**: `δ = 1 ≠ 0`. -/
theorem copyC_delta_ne_zero : copyC.δ ≠ 0 := one_ne_zero

/-- **`PermutationOk.noSelector` holds for `copyC`**: both permutation columns are advice. -/
theorem copyC_noSelector : ∀ col ∈ copyC.cs.permutation.columns,
    (match col.columnType with
     | .fixed => copyC.cs.hasSimpleSelectorCol col.index
     | _ => false) = false := by
  -- Two advice columns.
  intro col hcol
  simp only [copyC, copyCs, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hcol
  rcases hcol with rfl | rfl <;> rfl

/-- **`PermutationOk.cosets` fails for `copyC`**: `δ^(1·8) = 1`. So `PermutationOk copyC` fails,
    and through it `KeyOf copyC`, for this one field only. -/
theorem copyC_not_cosets :
    ¬ (∀ i, 0 < i → i < copyC.cs.permutation.columns.size → copyC.δ ^ (i * copyC.n) ≠ 1) := by
  -- At `i = 1`: `1 ^ 8 = 1`.
  intro h
  exact h 1 (by decide) (by rw [copyC_columns]; decide) (one_pow _)

/-- **With `δ = 1` a label forgets its column**: `label (σ c) = label c` for every cell, since
    `σ` keeps the row. Proof: `1 ^ j = 1`. -/
theorem copyC_label_σ (c : ℕ × ℕ) : copyC.label (copyC.σ c) = copyC.label c := by
  -- Both are `ω ^ c.2`.
  simp [Circuit.label, copyC]

/-- **The key data of `copyC` are those of `freeC`.**
    * In words: the two circuits have the same constraint system, domain (`k`, `ω`), `δ`, fixed
      columns, and sigma polynomials. Every field of `KeyOf` except `perm` reads the circuit
      only through these (and `n`, `usable`, computed from them), so a verifying key meets those
      fields for `copyC` exactly when it meets them for `freeC`: the key cannot carry the copy
      constraint.
    * Hypotheses: none.
    * Does not say: that `KeyOf` holds for either (it does not: `cosets` fails for both).
    * Proof: four fields by `rfl`; the sigma polynomials interpolate the same labels
      (`copyC_label_σ`). -/
theorem copyC_keyData :
    copyC.cs = freeC.cs ∧ copyC.k = freeC.k ∧ copyC.ω = freeC.ω ∧ copyC.δ = freeC.δ ∧
      copyC.fixed = freeC.fixed ∧ ∀ j, copyC.sigmaPoly j = freeC.sigmaPoly j := by
  -- The sigma polynomial of column `j` interpolates `label (σ (j, r))`, the same values.
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun j => ?_⟩
  unfold Circuit.sigmaPoly
  congr 1
  funext r
  exact copyC_label_σ (j, r)

/-- The table of the falsifier: `1` in advice column 0, row 0; `0` elsewhere. -/
def copyW : Assignment (Fr 17) where
  advice c r := if c = 0 ∧ r = 0 then 1 else 0

/-- **Falsifier of coset disjointness at the level of the relation.**
    * In words: `copyW` satisfies `freeC` (no copy constraint) and not `copyC` (cell `(0, 0)`
      holds `1`, cell `(1, 0)` holds `0`), at every challenge and public input; the two
      circuits have the same key data (`copyC_keyData`) and differ only by `σ`. A verifier that
      reads the key cannot tell them apart, so with coset disjointness dropped no such verifier
      enforces `copyC`'s copy constraint.
    * Hypotheses: none.
    * Does not say: that `Reference.verify` accepts a proof for `copyW` (no run; chapter §3).
    * Proof: `freeC` has no gate, lookup or trash argument, and `σ = id`; for `copyC`, the
      cell `(0, 0)` is usable (`copyC_usable`) and its copy reads `0 ≠ 1`. -/
theorem copyC_falsifier (chal inst : Array (Fr 17)) :
    freeC.Satisfied chal inst copyW ∧ ¬ copyC.Satisfied chal inst copyW := by
  -- Strategy: as in the docstring.
  refine ⟨⟨?_, fun c _ => rfl, ?_, ?_⟩, fun h => ?_⟩
  · intro g hg
    simp [freeC, copyC, copyCs, ConstraintSystem.default] at hg
  · intro L hL
    simp [freeC, copyC, copyCs, ConstraintSystem.default] at hL
  · intro T hT
    simp [freeC, copyC, copyCs, ConstraintSystem.default] at hT
  · have hmem : ((0, 0) : ℕ × ℕ) ∈ copyC.permCells := by
      simp only [Circuit.permCells, copyC_columns, copyC_usable, Set.mem_ofPred_eq]
      decide
    have h0 := h.copies _ hmem
    simp [Circuit.cell, copyC, copyCs, copyW] at h0

end Core

end Midfall.Security.Falsifiers
