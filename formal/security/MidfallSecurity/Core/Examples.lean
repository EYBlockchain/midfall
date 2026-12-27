import MidfallSecurity.Core.Batch
import MidfallSecurity.Core.Key

/-!
# Core.Examples: the Core definitions at small values (non-vacuity checks)

## What this file is
Examples, each proved, that the hypotheses Core defines can hold, and that `batchErr` computes
what it should at a small prime:

* `batchErr` at `p = 5`: with truncation off, `batchErr plain fc5 3 = 2`, so the bound
  `batchErr_powers` is attained; the root count behind it is evaluated by `decide`. With a cut
  that keeps no byte (`numBits = 0`), every weight is `0` and `batchErr = p`: the number is
  honest about a cut that destroys the batching.
* `PermutationOk`, `QueriesConsistent`, `LookupSelectorsBoolean`, `SelectorsLinear`, `DomainOk`
  all hold together on `tiny p`, the smallest circuit (one row, the empty constraint system), for
  every prime `p`.
* The same five hold together on `small`, a circuit over `Fr 17` with something to check: four
  rows (`ω = 4`), two permutation columns swapped by `σ` with `δ = 3` (so the cosets condition
  constrains a pair), and one lookup whose selector reads a boolean fixed column through a query
  the key names.

## What it is for
SECURITY-SPEC §8 rule V3: each hypothesis of a headline statement must be satisfiable. These
examples check the Core hypotheses on the smallest circuit Lean allows (`tiny`), where most of them
are vacuous, and on a circuit where each of them has an instance to check (`small`); a joint
witness with a real key (`KeyOf`) is layer I's (task W3.3).

## Where it sits
Imports `Core/Batch.lean` and `Core/Key.lean`. Imported by nothing (the root module adds it).

## The main declarations
`plain`, `fc5`, `roots_example`, `batchErr_plain_three`, `fc0`, `truncate_zero_bits`,
`batchErr_cut_nothing`; `tiny`, `tinyDomain` and `tiny_permutationOk`, `tiny_queriesConsistent`,
`tiny_lookupSelectorsBoolean`, `tiny_selectorsLinear`, `tiny_domainOk`; `selQuery`, `smallCs`,
`small`, `smallDomain`, `small_columns` and the five `small_*` theorems.

## How to read it
Each example names the definition it exercises; its docstring says what the example shows and what
it does not.

## What it does not do
No example of `KeyOf`, `EnvOk` or `SrsOf` (layer I). Neither circuit has a gate, a trash argument
or a simple selector, so `SelectorsLinear` is checked on lookups only; the examples show that the
predicates are not contradictory, not that a circuit the Rust prover makes meets them.
-/

set_option autoImplicit false

open Midfall.Halo2

namespace Midfall.Security.CoreExamples

/-- `5` is prime, for the examples at `Fr 5`. -/
local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ### `batchErr` at `p = 5` -/

/-- A profile with truncation off. The other features do not enter `batchErr`. -/
def plain : Features := { Features.solidity with truncatedChallenges := false }

/-- Field constants for `Fr 5`. Only `numBits` enters `batchErr`, and only when truncation is on;
    the others are placeholders (`5` has 3 bits, `5 - 1 = 2 ^ 2`, `2` has order 4). -/
def fc5 : FieldConsts (Fr 5) := { numBits := 3, s := 2, rootOfUnity := 2, zeta := 1 }

/-- **The root count, decided.** In words: over `Fr 5`, the error vector `(2, 2, 1)`, that is the
    polynomial `c ^ 2 + 2c + 2 = (c - 1)(c - 2)`, vanishes at exactly two challenges.
    Proof: `decide` evaluates the filter over the five elements. -/
theorem roots_example :
    ((Finset.univ : Finset (Fr 5)).filter fun c =>
      ∑ j : Fin 3, c ^ (j : ℕ) * (![2, 2, 1] : Fin 3 → Fr 5) j = 0).card = 2 := by
  decide

/-- **`batchErr` at a small prime: `batchErr plain fc5 3 = 2`.**

    * In words: with truncation off, the largest number of challenges in `Fr 5` that send one
      non-zero vector of three errors to zero is exactly `2`. So `batchErr_powers` (`≤ n - 1`) is
      attained, and `batchErr` is not a vacuous bound.
    * Hypotheses: none.
    * Does not say: anything about truncated weights.
    * Proof: `≤` is `batchErr_powers`; `≥` is `ncard_le_batchErr` at `e = (2, 2, 1)`, whose set
      of bad challenges is that of `roots_example` once the weights are read as `c ^ j`
      (`powers_getD`). -/
theorem batchErr_plain_three : batchErr plain fc5 3 = 2 := by
  -- Strategy: the two inequalities, as in the docstring.
  refine le_antisymm (batchErr_powers plain fc5 3 rfl) ?_
  have he : (![2, 2, 1] : Fin 3 → Fr 5) ≠ 0 := by
    intro h
    have := congrFun h 2
    revert this
    decide
  refine le_trans (le_of_eq ?_) (ncard_le_batchErr plain fc5 3 _ he)
  -- The set of `ncard_le_batchErr` is the filter of `roots_example`.
  have hw : ∀ (c : Fr 5) (j : Fin 3), (batchWeights plain fc5 c 3).getD j 0 = c ^ (j : ℕ) := by
    intro c j
    simp only [batchWeights, plain, Bool.false_eq_true, ite_false]
    exact powers_getD c 3 j j.2
  simp only [hw]
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, roots_example]

/-- Field constants for `Fr 5` with a cut that keeps no byte (`numBits = 0`). -/
def fc0 : FieldConsts (Fr 5) := { numBits := 0, s := 2, rootOfUnity := 2, zeta := 1 }

/-- A cut that keeps no byte sends everything to `0`. Used by `batchErr_cut_nothing`. -/
theorem truncate_zero_bits (x : Fr 5) : truncate 0 x = 0 := by
  -- `truncate_eq_mod`: zero bytes are kept, so the value is taken modulo `256 ^ 0 = 1`.
  rw [truncate_eq_mod, show divCeil (divCeil 0 8) 2 = 0 by decide, Nat.zero_min, pow_zero,
    Nat.mod_one, Nat.cast_zero]

/-- **`batchErr` sees a cut that destroys the batching: `batchErr Features.solidity fc0 2 = 5`.**

    * In words: if the cut keeps no byte, every weight is `0`, every challenge sends every error
      vector to zero, and `batchErr` is the size of the field. A statement bounded by `batchErr`
      then says nothing, as it should: `batchErr` is a defined number, not a hypothesis that
      could hide the failure.
    * Hypotheses: none (`numBits = 0` is not the deployed width; `batchErr_two` needs `255`).
    * Does not say: anything at the deployed width.
    * Proof: every set in the supremum is `univ` (`truncate_zero_bits`); `≥` at `e = (1, 0)`. -/
theorem batchErr_cut_nothing : batchErr Features.solidity fc0 2 = 5 := by
  -- Strategy. 1. Every weight is `0`, so every set is `univ`, of 5 elements. 2. `≤` by
  -- `ciSup_le'`; `≥` by `ncard_le_batchErr` at `(1, 0)`.
  have hw : ∀ (c : Fr 5) (j : ℕ), (batchWeights Features.solidity fc0 c 2).getD j 0 = 0 := by
    intro c j
    simp only [batchWeights, Features.solidity, ite_true, truncatedPowers, fc0,
      Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
    cases (powers c 2)[j]? <;> simp [truncate_zero_bits]
  have hset : ∀ e : Fin 2 → Fr 5,
      {c : Fr 5 | ∑ j : Fin 2, (batchWeights Features.solidity fc0 c 2).getD j 0 * e j = 0} =
        Set.univ := by
    intro e
    ext c
    simp [hw]
  have h5 : (Set.univ : Set (Fr 5)).ncard = 5 := by
    rw [Set.ncard_univ, Nat.card_zmod]
  refine le_antisymm (ciSup_le' fun e => ?_) ?_
  · rw [hset e.1, h5]
  · have he : (![1, 0] : Fin 2 → Fr 5) ≠ 0 := by
      intro h
      have := congrFun h 0
      revert this
      decide
    have := ncard_le_batchErr Features.solidity fc0 2 _ he
    rwa [hset, h5] at this

/-! ### The hypotheses on a circuit, on the smallest circuit -/

/-- **The smallest circuit**: one row (`k = 0`), `ω = 1`, `δ = 1`, the empty constraint system
    (no gate, no lookup, no trash argument, no permutation column), every fixed cell `0`, `σ` the
    identity. -/
def tiny (p : ℕ) [Fact (Nat.Prime p)] : Circuit (Fr p) where
  cs := ConstraintSystem.default
  k := 0
  ω := 1
  δ := 1
  fixed := fun _ _ => 0
  σ := id

/-- A domain record for one row: `n = 1`, `ω = 1`, its inverse and `1 / n` both `1`. The fields
    `DomainOk` does not constrain (the extended domain) are set to `1` or `0`. -/
def tinyDomain (p : ℕ) [Fact (Nat.Prime p)] : EvaluationDomain (Fr p) where
  n := 1
  k := 0
  extendedK := 0
  omega := 1
  omegaInv := 1
  extendedOmega := 1
  extendedOmegaInv := 1
  gCoset := 1
  gCosetInv := 1
  quotientPolyDegree := 0
  ifftDivisor := 1
  extendedIfftDivisor := 1
  tEvaluations := #[]
  barycentricWeight := 1

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- **`PermutationOk` can hold**: on `tiny p`, for every prime `p`.
    Does not say: anything with a permutation column (the cosets condition is vacuous here).
    Proof: `σ = id` is a bijection of any set; `δ = 1 ≠ 0`; no column. -/
theorem tiny_permutationOk : PermutationOk (tiny p) where
  bij := Set.bijOn_id _
  delta_ne_zero := one_ne_zero
  cosets := by
    intro i _ hi
    simp [tiny, ConstraintSystem.default, PermutationArgument.new] at hi
  noSelector := by
    intro col hcol
    simp [tiny, ConstraintSystem.default, PermutationArgument.new] at hcol

/-- **`QueriesConsistent` can hold**: on the empty constraint system, which has no expression.
    Proof: `quotientPolys` of it is empty. -/
theorem tiny_queriesConsistent : QueriesConsistent (tiny p).cs := by
  -- No expression to read.
  intro e he
  simp [tiny, ConstraintSystem.default, Midfall.Spec.quotientPolys] at he

/-- **`LookupSelectorsBoolean` can hold**: on `tiny p`, which has no lookup.
    Proof: no lookup. -/
theorem tiny_lookupSelectorsBoolean : LookupSelectorsBoolean (tiny p) := by
  -- No lookup to check.
  intro L hL
  simp [tiny, ConstraintSystem.default] at hL

/-- **`SelectorsLinear` can hold**: on `tiny p`, which has no gate, lookup or trash argument.
    Proof: the three parts quantify over empty arrays. -/
theorem tiny_selectorsLinear : SelectorsLinear (tiny p) := by
  -- Each part quantifies over an empty array.
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    simp [tiny, ConstraintSystem.default] at hg
  · intro L hL
    simp [tiny, ConstraintSystem.default] at hL
  · intro T hT
    simp [tiny, ConstraintSystem.default] at hT

/-- **`DomainOk` can hold**: `tinyDomain p` is the domain of `tiny p`.
    Does not say: anything for more than one row. Proof: field by field; `1` is a primitive first
    root of unity (`IsPrimitiveRoot.one`). -/
theorem tiny_domainOk : DomainOk (tinyDomain p) (tiny p).k (tiny p).ω where
  rows := rfl
  logRows := rfl
  omega := rfl
  primitive := IsPrimitiveRoot.one
  omegaInv := inv_one.symm
  bary := by simp [tinyDomain, tiny]

/-! ### The same hypotheses on a circuit with something to check -/

/-- `17` is prime, for the examples at `Fr 17`. -/
local instance fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- The query of fixed column `0` at the current row; it is query `0` of the key. -/
def selQuery : FixedQuery := { index := some 0, columnIndex := 0, rotation := .cur }

/-- The constraint system of `small`: one fixed column (read as a lookup selector, through query
    `0`), two advice columns, both in the permutation argument, and one lookup whose selector is
    that fixed column, with one constant input tuple and a constant table. No gate, no trash
    argument, no simple selector. -/
def smallCs : ConstraintSystem (Fr 17) :=
  { ConstraintSystem.default with
    numFixedColumns := 1
    numAdviceColumns := 2
    fixedQueries := #[(⟨0, .fixed⟩, .cur)]
    permutation := { columns := #[⟨0, .advice ⟨⟨0⟩⟩⟩, ⟨1, .advice ⟨⟨0⟩⟩⟩] }
    lookups := #[{ name := "lookup", selector := .fixed selQuery,
                   inputExpressions := #[#[.constant 0]], tableExpressions := #[.constant 0] }] }

/-- **A circuit with something to check**: four rows (`k = 2`) over `Fr 17`, `ω = 4` (of order
    4), `δ = 3` (a generator of the units, so the two cosets `H` and `3H` are disjoint), the
    fixed column `1` on row `0` and `0` elsewhere (a boolean selector), and `σ` swapping the two
    permutation columns row by row. -/
def small : Circuit (Fr 17) where
  cs := smallCs
  k := 2
  ω := 4
  δ := 3
  fixed := fun _ r => if r = 0 then 1 else 0
  σ := fun c => (1 - c.1, c.2)

/-- The domain record of `small`: `n = 4`, `ω = 4`, its inverse, `1 / 4`. The fields `DomainOk`
    does not constrain are placeholders. -/
def smallDomain : EvaluationDomain (Fr 17) where
  n := 4
  k := 2
  extendedK := 2
  omega := 4
  omegaInv := 4⁻¹
  extendedOmega := 4
  extendedOmegaInv := 4⁻¹
  gCoset := 1
  gCosetInv := 1
  quotientPolyDegree := 1
  ifftDivisor := 4⁻¹
  extendedIfftDivisor := 4⁻¹
  tEvaluations := #[]
  barycentricWeight := ((2 ^ 2 : ℕ) : Fr 17)⁻¹

/-- `small` has two permutation columns. Used by `small_permutationOk`. -/
theorem small_columns : small.cs.permutation.columns.size = 2 := rfl

/-- **`PermutationOk` can hold with two columns**: on `small`.
    In words: the swap of the two columns is a bijection of the usable cells, and `3 ^ 4 ≠ 1`
    in `Fr 17`, so the cosets condition holds for the one pair it constrains.
    Proof: the swap `j ↦ 1 - j` is its own inverse on `j < 2`; the power is decided. -/
theorem small_permutationOk : PermutationOk small where
  bij := by
    -- `σ` maps the cells into themselves, is injective on them and onto them (each cell is the
    -- image of its swap); only the column index moves, and it stays below `2`.
    simp only [Circuit.permCells, small_columns]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ ⟨ha, hb⟩
      exact ⟨show 1 - a < 2 by omega, hb⟩
    · rintro ⟨a, b⟩ ⟨ha, _⟩ ⟨a', b'⟩ ⟨ha', _⟩ h
      simp only [small, Prod.mk.injEq] at h ha ha' ⊢
      omega
    · rintro ⟨a, b⟩ ⟨ha, hb⟩
      exact ⟨(1 - a, b), ⟨show 1 - a < 2 by omega, hb⟩, by
        simp only [small, Prod.mk.injEq, and_true]
        omega⟩
  delta_ne_zero := by decide
  cosets := by
    intro i hi0 hi2
    rw [small_columns] at hi2
    obtain rfl : i = 1 := by omega
    show (3 : Fr 17) ^ (1 * 2 ^ 2) ≠ 1
    decide
  noSelector := by
    intro col hcol
    simp only [small, smallCs, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hcol
    rcases hcol with rfl | rfl <;> rfl

/-- **`QueriesConsistent` can hold with a query**: on `smallCs`, whose one fixed query names the
    key's query `0` of column `0` at rotation `0`.
    Proof: the three expressions of the quotient are listed, then each is decided. -/
theorem small_queriesConsistent : QueriesConsistent small.cs := by
  -- `quotientPolys` is the selector, the input and the table expression of the lookup.
  intro e he
  simp only [small, smallCs, Midfall.Spec.quotientPolys, ConstraintSystem.default] at he
  simp at he
  rcases he with rfl | rfl | rfl <;> decide

/-- **`LookupSelectorsBoolean` can hold with a lookup**: on `small`, whose lookup selector reads a
    fixed column of zeros and ones, whatever the assignment, the public inputs and the challenges.
    Proof: the selector's value on any row is `if r = 0 then 1 else 0`. -/
theorem small_lookupSelectorsBoolean : LookupSelectorsBoolean small := by
  -- One lookup; its selector reads the fixed column at the rotated row.
  intro L hL chal inst w i _
  simp only [small, smallCs, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hL
  subst hL
  simp only [Circuit.denote, small, selQuery]
  split_ifs <;> simp

/-- **`SelectorsLinear` can hold with a lookup**: on `small`, which has no simple selector, so
    its lookup queries no simple-selector column.
    Proof: no gate and no trash argument; the lookup's expressions are decided. -/
theorem small_selectorsLinear : SelectorsLinear small := by
  -- Gates and trash arguments: none. The lookup: its selector and its two constants.
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    simp [small, smallCs, ConstraintSystem.default] at hg
  · intro L hL
    simp only [small, smallCs, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hL
    subst hL
    refine ⟨by decide, ?_, ?_⟩
    · intro ins hins e he
      simp at hins
      subst hins
      simp at he
      subst he
      decide
    · intro e he
      simp at he
      subst he
      decide
  · intro T hT
    simp [small, smallCs, ConstraintSystem.default] at hT

/-- **`DomainOk` can hold with four rows**: `smallDomain` is the domain of `small`.
    Proof: field by field; `4` has order exactly `4` in `Fr 17` (`4 ^ 2 = 16 ≠ 1`, `4 ^ 4 = 1`),
    decided power by power. -/
theorem small_domainOk : DomainOk smallDomain small.k small.ω where
  rows := rfl
  logRows := rfl
  omega := rfl
  primitive := by
    -- `IsPrimitiveRoot.mk_of_lt`: `4 ^ 4 = 1`, and no smaller positive power is `1`.
    refine IsPrimitiveRoot.mk_of_lt (4 : Fr 17) (by norm_num) (by decide) ?_
    intro l hl0 hl4
    have hl : l < 4 := hl4
    interval_cases l <;> decide
  omegaInv := rfl
  bary := rfl

end Midfall.Security.CoreExamples
