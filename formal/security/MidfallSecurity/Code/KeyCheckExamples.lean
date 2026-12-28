import MidfallSecurity.Code.KeyCheck
import MidfallSecurity.Core.Examples

/-!
# Code.KeyCheckExamples: the key checker accepts and rejects (non-vacuity of T9)

## Purpose
`keyCheck_sound` (`Code/KeyCheck.lean`) holds of a checker that always answers `false`. This
file rules that out: the checker answers `true` on the two circuits of `Core/Examples.lean`
(`tiny`, `small`) and on `wide`, a circuit of this file where every part has something to check
(a gate with a simple selector, a lookup whose selector varies with the row, a permutation that
moves all 16 usable cells). It also answers `false` on seven variants of `wide`, each breaking one
condition, so no part is vacuous either. Every answer on a literal circuit is computed by the
kernel (`decide`).
Security track, phase 6 (T9, task K3 of chapter K).

## Main definitions
* `wideCs`, `wide`: over `Fr 97`, 16 rows (`ω = 8`), `δ = 5`; two fixed columns (a simple
  selector, a lookup selector), two advice columns in the permutation; one gate
  `s · a₀`, one lookup of `a₁` under the selector `q₁`; `σ` a single cycle through the 16 usable
  cells.
* The seven variants `wideBadGate`, `wideBadQuery`, `wideAdviceSelector`, `wideNotBoolean`,
  `wideNotInjective`, `wideCosetClash`, `wideSelectorCopied`.

## Main statements
* `keyCheck_tiny` (every prime), `keyCheck_tiny_five`, `keyCheck_small`, `keyCheck_wide`: the
  checker answers `true`.
* `wide_keyOfConditions`: the four conditions hold on `wide` (from `keyCheck_sound`).
* `keyCheck_wideBadGate` … `keyCheck_wideSelectorCopied`: it answers `false`, each for the reason
  its docstring gives; for each, the part that fails is named and shown `false` by the kernel.

## Proof strategy
`decide`: the kernel evaluates the checker on the literal circuit (no `native_decide`).
`keyCheck_tiny` for a variable prime unfolds the checker on the empty constraint system; the only
non-trivial step is `(1 : Fr p) ≠ 0`.

## Assumptions
None.

## References
SECURITY-SPEC §7.8 (T9), §8 rule V3 (a falsifier per hypothesis); `Core/Examples.lean`.
-/

set_option autoImplicit false

open Midfall.Halo2 Midfall.Security.CoreExamples

namespace Midfall.Security.KeyCheckExamples

/-- `5` is prime, for `tiny 5`. -/
local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `17` is prime, for `small` (the same fact as `Core/Examples.lean`'s local instance). -/
local instance fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- `97` is prime, for `wide`. -/
local instance fact_prime_ninety_seven : Fact (Nat.Prime 97) := ⟨by norm_num⟩

/-! ### Core's two circuits -/

/-- **The checker accepts `tiny p`, for every prime `p`.**
    * In words: on the circuit of one row with the empty constraint system, every part answers
      `true`: no gate, lookup, trash argument or expression; no permutation column, so no cell;
      `δ = 1 ≠ 0`.
    * Does not say: anything that the empty circuit could not show; see `keyCheck_wide`.
    * Proof: unfold the checker; `1 ≠ 0` in a field. -/
theorem keyCheck_tiny (p : ℕ) [Fact (Nat.Prime p)] : keyCheck (tiny p) = true := by
  -- Every `all` is over an empty list; the one remaining test is `δ ≠ 0`.
  simp [keyCheck, KeyCheck.selectorsLinear, KeyCheck.queriesConsistent,
    KeyCheck.lookupSelectorsBoolean, KeyCheck.permutationOk, KeyCheck.sigmaMaps,
    KeyCheck.sigmaInjective, KeyCheck.forallCells, KeyCheck.cosetsDisjoint,
    KeyCheck.noSelectorColumn, tiny, ConstraintSystem.default, PermutationArgument.new,
    Midfall.Spec.quotientPolys]

/-- **The checker accepts `tiny 5`, computed by the kernel** (the same fact as `keyCheck_tiny`
    at `p = 5`, by evaluation rather than by rewriting). -/
theorem keyCheck_tiny_five : keyCheck (tiny 5) = true := by decide

/-- **The checker accepts `small`, computed by the kernel.**
    * In words: on Core's four-row circuit over `Fr 17` the four parts answer `true`: its
      lookup's selector reads only the fixed column, which is `1` on row `0` and `0` on the other
      three; the three expressions of the quotient are readable; `σ` swaps the two permutation
      columns on the usable rows and `3 ^ 4 ≠ 1`.
    * Note: `small.cs.blindingFactors` faults (its lookup's only input is a constant, of degree
      `0`, the panic at `logup.rs:237`), so `Circuit.blinding small = 0` and `small` has 3 usable
      rows, 6 cells. `KeyShape.blinding` would exclude this key; `keyCheck` does not read it.
    * Proof: `decide`. -/
theorem keyCheck_small : keyCheck small = true := by decide

/-! ### A circuit where every part has something to check -/

/-- The query of fixed column `0` (the simple selector) at the current row, query `0`. -/
def q0 : FixedQuery := { index := some 0, columnIndex := 0, rotation := .cur }

/-- The query of fixed column `1` (the lookup selector) at the current row, query `1`. -/
def q1 : FixedQuery := { index := some 1, columnIndex := 1, rotation := .cur }

/-- The query of advice column `0` at the current row, query `0`. -/
def a0 : AdviceQuery := { index := some 0, columnIndex := 0, rotation := .cur, phase := ⟨0⟩ }

/-- The query of advice column `1` at the current row, query `1`. -/
def a1 : AdviceQuery := { index := some 1, columnIndex := 1, rotation := .cur, phase := ⟨0⟩ }

/-- The constraint system of `wide`: two fixed columns (column `0` holds the simple selector `0`,
    column `1` a lookup selector), two advice columns, both in the permutation argument; one gate
    `q0 · a0` that queries the simple selector `0`; one lookup of `a1` into the constant table `0`
    under the selector `q1`. Its blinding factors compute (`7`), so 8 of the 16 rows are usable. -/
def wideCs : ConstraintSystem (Fr 97) :=
  { ConstraintSystem.default with
    numFixedColumns := 2
    numAdviceColumns := 2
    numSelectors := 1
    selectorFlags := #[{ isSimple := true, colIdx := some 0 }]
    gates := #[{ name := "gate", constraintNames := #["s * a0"],
                 polys := #[.product (.fixed q0) (.advice a0)],
                 queriedSelectors := #[{ index := 0, isSimple := true }], queriedCells := #[] }]
    fixedQueries := #[(⟨0, .fixed⟩, .cur), (⟨1, .fixed⟩, .cur)]
    adviceQueries := #[(⟨0, .advice ⟨⟨0⟩⟩⟩, .cur), (⟨1, .advice ⟨⟨0⟩⟩⟩, .cur)]
    numAdviceQueries := #[1, 1]
    permutation := { columns := #[⟨0, .advice ⟨⟨0⟩⟩⟩, ⟨1, .advice ⟨⟨0⟩⟩⟩] }
    lookups := #[{ name := "lookup", selector := .fixed q1,
                   inputExpressions := #[#[.advice a1]], tableExpressions := #[.constant 0] }] }

/-- The fixed columns of `wide`: column `0` (the simple selector) is `1` on the 8 usable rows and
    `0` after; column `1` (the lookup selector) is `1` on even rows and `0` on odd ones. -/
def wideFixed (c r : ℕ) : Fr 97 :=
  if c = 0 then (if r < 8 then 1 else 0) else (if r % 2 = 0 then 1 else 0)

/-- The permutation of `wide`: on the usable rows, `(0, r) ↦ (1, r)` and `(1, r) ↦ (0, r + 1 mod
    8)`, one cycle through the 16 usable cells; the identity elsewhere. -/
def wideSigma (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.2 < 8 then (if x.1 = 0 then (1, x.2) else (0, (x.2 + 1) % 8)) else x

/-- **A circuit with something to check in every part**: `wideCs` over `Fr 97` with 16 rows
    (`k = 4`; `ω = 8` has order 16), `δ = 5` (a generator of the units, so `5 ^ 16` has order 6
    and the two cosets are disjoint), the fixed columns `wideFixed`, the permutation
    `wideSigma`. -/
def wide : Circuit (Fr 97) where
  cs := wideCs
  k := 4
  ω := 8
  δ := 5
  fixed := wideFixed
  σ := wideSigma

/-- `wide` has 8 usable rows: its blinding factors are `7` and `16 - (7 + 1) = 8`. -/
theorem wide_usable : wide.usable = 8 := by decide

/-- **The checker accepts `wide`, computed by the kernel.**
    * In words: the gate is its simple selector times `a0`; the four expressions of the quotient
      name the key's queries; the lookup selector reads a fixed column of zeros and ones on all 16
      rows; `σ` is a bijection of the 16 usable cells, `5 ≠ 0`, `5 ^ 16 ≠ 1`, no permutation
      column holds a selector.
    * Proof: `decide`. -/
theorem keyCheck_wide : keyCheck wide = true := by decide

/-- **The four conditions hold on `wide`**, from the checker's answer and `keyCheck_sound`: the
    route by which the deployed circuit's conditions are to be established (chapter K). -/
theorem wide_keyOfConditions :
    SelectorsLinear wide ∧ QueriesConsistent wide.cs ∧ LookupSelectorsBoolean wide ∧
      PermutationOk wide :=
  keyCheck_sound wide keyCheck_wide

/-! ### Seven circuits the checker rejects, one per kind of failure -/

/-- `wide` with the gate polynomial `a0` alone, while the gate still queries the simple selector:
    the verifier would check `s · a0`, a different constraint (SPEC §10.2). -/
def wideBadGate : Circuit (Fr 97) :=
  { wide with cs := { wideCs with
      gates := #[{ name := "gate", constraintNames := #["a0"], polys := #[.advice a0],
                   queriedSelectors := #[{ index := 0, isSimple := true }],
                   queriedCells := #[] }] } }

/-- **Rejected: a gate not linear in its selector.** Part 1 answers `false`. -/
theorem keyCheck_wideBadGate :
    KeyCheck.selectorsLinear wideBadGate = false ∧ keyCheck wideBadGate = false := by decide

/-- `wide` with the lookup selector's query naming query `0`, which is of column `0`, while the
    node reads column `1`: the verifier would read the other column's evaluation. -/
def wideBadQuery : Circuit (Fr 97) :=
  { wide with cs := { wideCs with
      lookups := #[{ name := "lookup",
                     selector := .fixed { index := some 0, columnIndex := 1, rotation := .cur },
                     inputExpressions := #[#[.advice a1]],
                     tableExpressions := #[.constant 0] }] } }

/-- **Rejected: a query whose index names another column.** Part 2 answers `false`. -/
theorem keyCheck_wideBadQuery :
    KeyCheck.queriesConsistent wideBadQuery.cs = false ∧ keyCheck wideBadQuery = false := by
  decide

/-- `wide` with the lookup selector `a0`, an advice query: the prover chooses it. -/
def wideAdviceSelector : Circuit (Fr 97) :=
  { wide with cs := { wideCs with
      lookups := #[{ name := "lookup", selector := .advice a0,
                     inputExpressions := #[#[.advice a1]],
                     tableExpressions := #[.constant 0] }] } }

/-- **Rejected: a lookup selector the prover chooses.** Part 3 answers `false` on the syntactic
    test, though the other parts accept. -/
theorem keyCheck_wideAdviceSelector :
    KeyCheck.lookupSelectorsBoolean wideAdviceSelector = false ∧
      KeyCheck.queriesConsistent wideAdviceSelector.cs = true ∧
      keyCheck wideAdviceSelector = false := by decide

/-- `wide` with the lookup selector column `2` on row `3` (and as `wide` elsewhere): a selector
    value other than `0` and `1` lets a prover cancel a non-member (SPEC §10.4). -/
def wideNotBoolean : Circuit (Fr 97) :=
  { wide with fixed := fun c r => if c = 1 ∧ r = 3 then 2 else wideFixed c r }

/-- **Rejected: a lookup selector equal to `2` on one row.** Part 3 answers `false` on the
    values. -/
theorem keyCheck_wideNotBoolean :
    KeyCheck.lookupSelectorsBoolean wideNotBoolean = false ∧ keyCheck wideNotBoolean = false := by
  decide

/-- `wide` with `σ` sending every cell to `(0, 0)`: into the cells, not injective. -/
def wideNotInjective : Circuit (Fr 97) := { wide with σ := fun _ => (0, 0) }

/-- **Rejected: a `σ` that is not injective.** Part 4 answers `false` at `sigmaInjective`, while
    `sigmaMaps` accepts. -/
theorem keyCheck_wideNotInjective :
    KeyCheck.sigmaMaps wideNotInjective = true ∧
      KeyCheck.sigmaInjective wideNotInjective = false ∧ keyCheck wideNotInjective = false := by
  decide

/-- `wide` with `δ = ω = 8`, in the subgroup `H` of the 16-th roots: the coset `δ · H` is `H`
    and the labels of the two columns coincide. -/
def wideCosetClash : Circuit (Fr 97) := { wide with δ := 8 }

/-- **Rejected: a `δ` whose cosets overlap.** Part 4 answers `false` at `cosetsDisjoint`. -/
theorem keyCheck_wideCosetClash :
    KeyCheck.cosetsDisjoint wideCosetClash = false ∧ keyCheck wideCosetClash = false := by
  decide

/-- `wide` with the simple-selector column `0` also in the permutation argument (as a third
    column, `σ` unchanged on it). The verifier does not read a simple selector's evaluation, so
    the permutation would read a value it never checks. -/
def wideSelectorCopied : Circuit (Fr 97) :=
  { wide with cs := { wideCs with
      permutation := { columns := #[⟨0, .advice ⟨⟨0⟩⟩⟩, ⟨1, .advice ⟨⟨0⟩⟩⟩, ⟨0, .fixed⟩] } } }

/-- **Rejected: a selector column in the permutation.** Part 4 answers `false` at
    `noSelectorColumn`. -/
theorem keyCheck_wideSelectorCopied :
    KeyCheck.noSelectorColumn wideSelectorCopied = false ∧
      keyCheck wideSelectorCopied = false := by decide

end Midfall.Security.KeyCheckExamples
