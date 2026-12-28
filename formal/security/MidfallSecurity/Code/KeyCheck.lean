import MidfallSecurity.Statements

/-!
# Code.KeyCheck: a Boolean checker for the four conditions of `KeyOf` about the circuit (T9)

## Purpose
SECURITY-SPEC §7.8, claim T9, first half (`Statements.KeyCheckSound`); DELEGATION W6.1. Four
hypotheses of `KeyOf` (`Core/Key.lean`) are about the circuit alone, not about the key or the
setup: `SelectorsLinear`, `QueriesConsistent`, `LookupSelectorsBoolean`, `PermutationOk`.
Soundness of a deployed circuit is conditional on them (SPEC §10.2, §10.4) and nothing in the
Rust code checks them. This file gives a computable checker `keyCheck` and proves that its answer
`true` implies all four. The second half of T9 (`Statements.KeyCheckAccepts`: the checker
answers `true` on the deployed circuit) needs the deployed circuit's fixed columns and
permutation, which the verifying key does not carry; chapter K (`docs/security/K-keycheck.md`)
says what to export and how to run it. Belongs to the security track, phase 6 (code properties).

## Main definitions
* `KeyCheck.selectorsLinear`: `SelectorsLinear` read as a Boolean, gate by gate, lookup by
  lookup, trash argument by trash argument.
* `KeyCheck.queriesConsistent`: every polynomial of the quotient is readable.
* `KeyCheck.fixedOnly`: an expression reads no advice column, no instance column and no
  challenge, so its value on a row depends on the fixed columns only.
* `KeyCheck.lookupSelectorsBoolean`: every lookup selector is `fixedOnly`, and its value is `0`
  or `1` on each of the `n` rows.
* `KeyCheck.forallCells`: a Boolean test on every cell `(j, r)`, `j < cols`, `r < u`; at the
  number of permutation columns and of usable rows, every usable cell of the permutation argument.
* `KeyCheck.sigmaInverse`: an array that undoes `σ` on the usable cells (cells numbered by
  `cellCode`).
* `KeyCheck.permutationOk`: `σ` maps the usable cells into themselves, the array undoes it (so
  `σ` is injective there), `δ ≠ 0`, `(δ ^ n) ^ i ≠ 1` for `0 < i <` the number of permutation
  columns, and no permutation column holds a simple selector.
* `keyCheck`: the four parts, in this order, joined by `&&`.

## Main statements
* `KeyCheck.selectorsLinear_iff`, `KeyCheck.queriesConsistent_iff`: the first two parts are
  exact: they answer `true` exactly when the condition holds.
* `KeyCheck.lookupSelectorsBoolean_sound`: the third part answering `true` implies
  `LookupSelectorsBoolean`. Not an equivalence: a selector that reads an advice column through a
  factor that is always `0` is boolean, and the part rejects it.
* `KeyCheck.permutationOk_sound`: the fourth part answering `true` implies `PermutationOk`.
  Proved in this direction only: the converse (a bijection passes, as the array the part builds
  then undoes it) is true but not proved here, and T9 does not need it.
* `keyCheck_sound`: **T9, first half**, `Statements.KeyCheckSound keyCheck`.

## Proof strategy
* The syntactic parts: `List.all_eq_true` turns each `all` into a bounded quantifier; the only
  step that is not a rewrite is the `match` on the gate's first simple selector, done by cases.
* Lookup selectors: induction on the expression (`denote_fixedOnly`): a `fixedOnly` expression
  has the same value under any challenges, public inputs and assignment, so its value under the
  empty ones, which the part computes on the `n` rows, is its value under all of them.
* Permutation: (1) the part's first test is `MapsTo σ cells cells`. (2) Injectivity from the
  array: if `σ x = σ y` then `code x = inv[code (σ x)] = inv[code (σ y)] = code y`, and `code`
  is injective on cells (`cellCode_inj`, division and remainder by the number of usable rows).
  How the array is built does not enter the proof: any array passing the test is a certificate.
  (3) A map of a finite set into itself that is injective is a bijection
  (`Set.Finite.injOn_iff_bijOn_of_mapsTo`). (4) `δ ^ n` is computed by `k` squarings
  (`powTwoPow_eq`), and `δ ^ (i * n) = (δ ^ n) ^ i`.

## Assumptions
None. No `sorry`. The checker trusts nothing; whether the data given to it are the deployed
circuit's is the second half's question (chapter K).

## References
SECURITY-SPEC §7.8 (T9), §10.2 (gates and their first simple selector), §10.4 (boolean lookup
selectors); `Core/Key.lean` for the four conditions; DELEGATION phase 6, W6.1. Rust at the pin
`33281c58`: `proofs/src/plonk/permutation/keygen.rs:31-104` (the mapping `σ` is the identity on
every cell and changed by swaps only between usable cells, `proofs/src/plonk/keygen.rs:150`),
`proofs/src/plonk/keygen.rs:257-283` (the fixed columns, selectors included).
-/

set_option autoImplicit false

open Midfall.Halo2

namespace Midfall.Security

namespace KeyCheck

variable {p : ℕ}

/-! ### Part 1: gates attached to their first simple selector (`SelectorsLinear`) -/

/-- The condition of `SelectorsLinear` on one polynomial `Q` of the gate `g`: if the gate has a
    first simple selector `s`, then `Q` is linear in the query of `s`'s column and that column
    holds a simple selector; otherwise `Q` queries no simple-selector column. -/
def gatePolyOk (cs : ConstraintSystem (Fr p)) (g : Gate (Fr p)) (Q : Expression (Fr p)) : Bool :=
  match Midfall.Spec.firstSimple g with
  | some s => linearIn cs s.index Q && cs.hasSimpleSelectorCol s.index
  | none => noSimple cs Q

/-- The condition of `SelectorsLinear` on one lookup: its selector, its input expressions and its
    table expressions query no simple-selector column. -/
def lookupNoSimple (cs : ConstraintSystem (Fr p)) (L : LogupBatchedArgument (Fr p)) : Bool :=
  noSimple cs L.selector &&
    L.inputExpressions.toList.all (fun ins => ins.toList.all (noSimple cs)) &&
    L.tableExpressions.toList.all (noSimple cs)

/-- The condition of `SelectorsLinear` on one trash argument: its selector and its constraint
    expressions query no simple-selector column. -/
def trashNoSimple (cs : ConstraintSystem (Fr p)) (T : TrashArgument (Fr p)) : Bool :=
  noSimple cs T.selector && T.constraintExpressions.toList.all (noSimple cs)

/-- **Part 1 of the checker**: `SelectorsLinear`, decided on the constraint system. -/
def selectorsLinear (C : Circuit (Fr p)) : Bool :=
  C.cs.gates.toList.all (fun g => g.polys.toList.all (gatePolyOk C.cs g)) &&
    C.cs.lookups.toList.all (lookupNoSimple C.cs) &&
    C.cs.trashcans.toList.all (trashNoSimple C.cs)

/-- `gatePolyOk` answers `true` exactly when the `match` of `SelectorsLinear` holds. Used by
    `selectorsLinear_iff`. -/
theorem gatePolyOk_iff (cs : ConstraintSystem (Fr p)) (g : Gate (Fr p)) (Q : Expression (Fr p)) :
    gatePolyOk cs g Q = true ↔
      (match Midfall.Spec.firstSimple g with
       | some s => linearIn cs s.index Q = true ∧ cs.hasSimpleSelectorCol s.index = true
       | none => noSimple cs Q = true) := by
  -- Both sides are the same `match`; split it and compare the arms.
  unfold gatePolyOk
  split <;> simp

/-- **Part 1 is exact: `selectorsLinear C = true ↔ SelectorsLinear C`.**

    * In words: the Boolean part answers `true` exactly when every gate is its first simple
      selector times a selector-free polynomial, and no lookup or trash argument queries a
      simple-selector column.
    * Hypotheses: none.
    * Does not say: anything about the other three conditions.
    * Used by: `keyCheck_sound`. -/
theorem selectorsLinear_iff (C : Circuit (Fr p)) :
    selectorsLinear C = true ↔ SelectorsLinear C := by
  -- Each `all` is a bounded quantifier over the array's list (`List.all_eq_true`, `Array.mem_def`);
  -- the gate arm is `gatePolyOk_iff`. The two sides are then the same up to the name of the
  -- auxiliary function of the `match` on `firstSimple`, so they agree by unfolding (`Iff.rfl`).
  simp only [selectorsLinear, SelectorsLinear, lookupNoSimple, trashNoSimple, Bool.and_eq_true,
    List.all_eq_true, gatePolyOk_iff, ← Array.mem_def, and_assoc]
  exact Iff.rfl

/-! ### Part 2: queries consistent (`QueriesConsistent`) -/

/-- **Part 2 of the checker**: every polynomial of the quotient is readable (no virtual selector,
    every query names the key's query of its column and rotation, every challenge declared). -/
def queriesConsistent (cs : ConstraintSystem (Fr p)) : Bool :=
  (Midfall.Spec.quotientPolys cs).all (fun e => e.readable cs)

/-- **Part 2 is exact: `queriesConsistent cs = true ↔ QueriesConsistent cs`.**

    * In words: the Boolean part answers `true` exactly when every expression of the quotient
      is readable.
    * Hypotheses: none. Does not say: anything else. Used by: `keyCheck_sound`. -/
theorem queriesConsistent_iff (cs : ConstraintSystem (Fr p)) :
    queriesConsistent cs = true ↔ QueriesConsistent cs := by
  -- `List.all_eq_true`, then the two quantifiers are the same.
  simp only [queriesConsistent, QueriesConsistent, List.all_eq_true]

/-! ### Part 3: lookup selectors 0 or 1 (`LookupSelectorsBoolean`) -/

/-- **The expression reads fixed columns only**: no advice query, no instance query, no
    challenge. Constants, fixed queries and virtual selectors (which `Circuit.denote` reads as
    `0`) are allowed. The syntactic condition under which a selector's value on a row does not
    depend on the prover. -/
def fixedOnly {F : Type} : Expression F → Bool
  | .advice _ | .instance _ | .challenge _ => false
  | .negated a | .scaled a _ => fixedOnly a
  | .sum a b | .product a b => fixedOnly a && fixedOnly b
  | .constant _ | .selector _ | .fixed _ => true

/-- The assignment with every advice cell `0`; any assignment would do (`denote_fixedOnly`). -/
def zeroAssignment (F : Type) [Zero F] : Assignment F := ⟨fun _ _ => 0⟩

/-- The value of an expression on row `i` with no challenge, no public input and the zero
    assignment. For a `fixedOnly` expression it is the value under any of them
    (`denote_eq_fixedValue`). -/
def fixedValue {F : Type} [Field F] (C : Circuit F) (i : ℕ) (e : Expression F) : F :=
  C.denote #[] #[] (zeroAssignment F) i e

/-- **A `fixedOnly` expression has the same value under any challenges, public inputs and
    assignment.** By induction on the expression; the three leaves that would differ are
    excluded by `fixedOnly`. Used by `denote_eq_fixedValue`. -/
theorem denote_fixedOnly {F : Type} [Field F] (C : Circuit F) (chal inst chal' inst' : Array F)
    (w w' : Assignment F) (i : ℕ) :
    ∀ e : Expression F, fixedOnly e = true →
      C.denote chal inst w i e = C.denote chal' inst' w' i e
  | .constant _, _ => rfl
  | .selector _, _ => rfl
  | .fixed _, _ => rfl
  | .advice _, h => by simp [fixedOnly] at h
  | .instance _, h => by simp [fixedOnly] at h
  | .challenge _, h => by simp [fixedOnly] at h
  | .negated a, h => by
      simp only [Circuit.denote]
      rw [denote_fixedOnly C chal inst chal' inst' w w' i a h]
  | .scaled a s, h => by
      simp only [Circuit.denote]
      rw [denote_fixedOnly C chal inst chal' inst' w w' i a h]
  | .sum a b, h => by
      simp only [fixedOnly, Bool.and_eq_true] at h
      simp only [Circuit.denote]
      rw [denote_fixedOnly C chal inst chal' inst' w w' i a h.1,
        denote_fixedOnly C chal inst chal' inst' w w' i b h.2]
  | .product a b, h => by
      simp only [fixedOnly, Bool.and_eq_true] at h
      simp only [Circuit.denote]
      rw [denote_fixedOnly C chal inst chal' inst' w w' i a h.1,
        denote_fixedOnly C chal inst chal' inst' w w' i b h.2]

/-- A `fixedOnly` expression's value is its `fixedValue`. Used by
    `lookupSelectorsBoolean_sound`. -/
theorem denote_eq_fixedValue {F : Type} [Field F] (C : Circuit F) (chal inst : Array F)
    (w : Assignment F) (i : ℕ) (e : Expression F) (h : fixedOnly e = true) :
    C.denote chal inst w i e = fixedValue C i e :=
  denote_fixedOnly C chal inst #[] #[] w (zeroAssignment F) i e h

/-- `x` is `0` or `1`. -/
def isBool (x : Fr p) : Bool := decide (x = 0) || decide (x = 1)

/-- The condition of part 3 on one lookup: its selector reads fixed columns only, and its value
    is `0` or `1` on each of the `n` rows. -/
def lookupSelectorOk [Fact (Nat.Prime p)] (C : Circuit (Fr p)) (L : LogupBatchedArgument (Fr p)) : Bool :=
  fixedOnly L.selector && (List.range C.n).all (fun i => isBool (fixedValue C i L.selector))

/-- **Part 3 of the checker**: every lookup selector reads fixed columns only and is `0` or `1`
    on every row. -/
def lookupSelectorsBoolean [Fact (Nat.Prime p)] (C : Circuit (Fr p)) : Bool :=
  C.cs.lookups.toList.all (lookupSelectorOk C)

/-- **Part 3 is sound: `lookupSelectorsBoolean C = true → LookupSelectorsBoolean C`.**

    * In words: if every lookup selector reads only fixed columns and is `0` or `1` on the `n`
      rows when computed from the fixed columns, then it is `0` or `1` on every row whatever the
      challenges, the public inputs and the assignment.
    * Hypotheses: the part's answer. The syntactic condition is what lets a check on one
      assignment speak for all of them: without it, a selector `a · s` with `a` an advice query
      is `0` on the zero assignment and `2` when the prover writes `a = 2`.
    * Does not say: the converse (see the module docstring).
    * Used by: `keyCheck_sound`. -/
theorem lookupSelectorsBoolean_sound [Fact (Nat.Prime p)] (C : Circuit (Fr p)) (h : lookupSelectorsBoolean C = true) :
    LookupSelectorsBoolean C := by
  -- 1. The part's test on the lookup `L` and the row `i`. 2. The value under the given
  -- challenges, inputs and assignment is the tested one (`denote_eq_fixedValue`).
  intro L hL chal inst w i hi
  simp only [lookupSelectorsBoolean, lookupSelectorOk, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨hfix, hrows⟩ := h L (Array.mem_def.mp hL)
  have hb := hrows i (List.mem_range.mpr hi)
  rw [denote_eq_fixedValue C chal inst w i _ hfix]
  simpa [isBool] using hb

/-! ### Part 4: the permutation (`PermutationOk`) -/

/-- **A test on every cell** `(j, r)` with `j < cols` and `r < u`; with `cols` the number of
    permutation columns and `u` the number of usable rows, every usable cell of the permutation
    argument (`forallCells_iff`). Written as two nested loops so that the compiled checker never
    holds the list of all cells (the deployed circuit has about 38 million); `cols` and `u` are
    arguments so that the callers compute them once, not once per cell. -/
def forallCells (cols u : ℕ) (P : ℕ × ℕ → Bool) : Bool :=
  (List.range cols).all fun j => (List.range u).all fun r => P (j, r)

/-- `forallCells` over the permutation columns and the usable rows answers `true` exactly when
    `P` holds on every cell of `C.permCells`. Used by `permutationOk_sound`. -/
theorem forallCells_iff (C : Circuit (Fr p)) (P : ℕ × ℕ → Bool) :
    forallCells C.cs.permutation.columns.size C.usable P = true ↔
      ∀ x ∈ C.permCells, P x = true := by
  -- Two bounded quantifiers over ranges against one over pairs.
  simp only [forallCells, List.all_eq_true, List.mem_range, Circuit.permCells, Set.mem_ofPred_eq]
  constructor
  · rintro h ⟨j, r⟩ ⟨hj, hr⟩
    exact h j hj r hr
  · intro h j hj r hr
    exact h (j, r) ⟨hj, hr⟩

/-- The number of cell `(j, r)` when each column has `u` usable rows: `r + j · u`. -/
def cellCode (u : ℕ) (x : ℕ × ℕ) : ℕ := x.2 + x.1 * u

/-- `cellCode u` is injective on pairs whose row is below `u`: the row is the remainder and the
    column the quotient of the division by `u`. Used by `permutationOk_sound`. -/
theorem cellCode_inj {u : ℕ} {x y : ℕ × ℕ} (hx : x.2 < u) (hy : y.2 < u)
    (h : cellCode u x = cellCode u y) : x = y := by
  -- Divide and take the remainder by `u` (positive, as `x.2 < u`).
  have hu : 0 < u := by omega
  have h1 : x.1 = y.1 := by
    have := congrArg (· / u) h
    simpa only [cellCode, Nat.add_mul_div_right _ _ hu, Nat.div_eq_of_lt hx,
      Nat.div_eq_of_lt hy, zero_add] using this
  have h2 : x.2 = y.2 := by
    have := congrArg (· % u) h
    simpa only [cellCode, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hy] using this
  exact Prod.ext h1 h2

/-- **An array that undoes `σ` on the cells** `(j, r)`, `j < cols`, `r < u`: entry
    `cellCode u (σ x)` is set to `cellCode u x`, for every cell `x` in order. If `σ` is injective
    on the cells, each entry is written at most once and the array undoes `σ`; if two cells have
    the same image, the later one overwrites the earlier, and the test of `sigmaInjective` fails
    on the earlier. Only that test is used in the proof, not how the array is built. -/
def sigmaInverse (σ : ℕ × ℕ → ℕ × ℕ) (cols u : ℕ) : Array ℕ :=
  (List.range cols).foldl
    (fun acc j => (List.range u).foldl
      (fun acc r => acc.setIfInBounds (cellCode u (σ (j, r))) (cellCode u (j, r))) acc)
    (Array.replicate (cols * u) 0)

/-- `σ` sends every usable cell to a usable cell. -/
def sigmaMaps (C : Circuit (Fr p)) : Bool :=
  let cols := C.cs.permutation.columns.size
  let u := C.usable
  forallCells cols u fun x => let y := C.σ x; decide (y.1 < cols) && decide (y.2 < u)

/-- `sigmaInverse` undoes `σ` on every usable cell; with `sigmaMaps`, `σ` is injective there. -/
def sigmaInjective (C : Circuit (Fr p)) : Bool :=
  let cols := C.cs.permutation.columns.size
  let u := C.usable
  let inv := sigmaInverse C.σ cols u
  forallCells cols u fun x => inv.getD (cellCode u (C.σ x)) 0 == cellCode u x

/-- `x ^ (2 ^ k)`, by `k` squarings. -/
def powTwoPow {M : Type} [Monoid M] (x : M) : ℕ → M
  | 0 => x
  | k + 1 => powTwoPow x k * powTwoPow x k

/-- `powTwoPow x k = x ^ (2 ^ k)`. Used by `permutationOk_sound`. -/
theorem powTwoPow_eq {M : Type} [Monoid M] (x : M) (k : ℕ) : powTwoPow x k = x ^ (2 ^ k) := by
  -- Induction on `k`: `x ^ (2 ^ (k + 1)) = (x ^ (2 ^ k)) ^ 2`.
  induction k with
  | zero => simp [powTwoPow]
  | succ k ih => rw [powTwoPow, ih, pow_succ, pow_mul, sq]

/-- The cosets `δ^i · H` are disjoint: `(δ ^ n) ^ i ≠ 1` for `0 < i <` the number of
    permutation columns. -/
def cosetsDisjoint (C : Circuit (Fr p)) : Bool :=
  let d := powTwoPow C.δ C.k
  (List.range C.cs.permutation.columns.size).all fun i => decide (i = 0) || decide (d ^ i ≠ 1)

/-- No permutation column is a fixed column that holds a simple selector. -/
def noSelectorColumn (C : Circuit (Fr p)) : Bool :=
  C.cs.permutation.columns.toList.all fun col =>
    !(match col.columnType with
      | .fixed => C.cs.hasSimpleSelectorCol col.index
      | _ => false)

/-- **Part 4 of the checker**: `σ` maps the usable cells into themselves and is undone there by
    `sigmaInverse`; `δ ≠ 0`; the cosets are disjoint; no permutation column holds a simple
    selector. -/
def permutationOk (C : Circuit (Fr p)) : Bool :=
  sigmaMaps C && sigmaInjective C && decide (C.δ ≠ 0) && cosetsDisjoint C && noSelectorColumn C

/-- **Part 4 is sound: `permutationOk C = true → PermutationOk C`.**

    * In words: if `σ` maps the usable cells into themselves and an array undoes it there, if
      `δ ≠ 0`, if `(δ ^ n) ^ i ≠ 1` for each column index `0 < i`, and if no permutation column
      holds a simple selector, then the four fields of `PermutationOk` hold.
    * Hypotheses: the part's answer.
    * Does not say: that the labels `δ ^ j · ω ^ r` are distinct; that follows from the cosets
      field when `ω` has order `n` (`DomainOk`, which is about the key and is not checked here).
    * Used by: `keyCheck_sound`. -/
theorem permutationOk_sound [Fact (Nat.Prime p)] (C : Circuit (Fr p)) (h : permutationOk C = true) :
    PermutationOk C := by
  -- Strategy. 1. `MapsTo` from `sigmaMaps`. 2. `InjOn` from `sigmaInjective`: equal images have
  -- equal codes, and the code is injective on cells (`cellCode_inj`). 3. `BijOn` from 1, 2 and
  -- the finiteness of the cells. 4. `δ ≠ 0` read off. 5. The cosets: `δ ^ (i * n) = (δ ^ n) ^ i`
  -- and `δ ^ n = powTwoPow δ k`. 6. The selector columns read off.
  simp only [permutationOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hmaps, hinj⟩, hδ⟩, hcos⟩, hsel⟩ := h
  -- Step 1.
  have hM : Set.MapsTo C.σ C.permCells C.permCells := by
    intro x hx
    simp only [sigmaMaps] at hmaps
    have := (forallCells_iff C _).mp hmaps x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  -- Step 2.
  have hI : Set.InjOn C.σ C.permCells := by
    intro x hx y hy hxy
    simp only [sigmaInjective] at hinj
    have hcx := (forallCells_iff C _).mp hinj x hx
    have hcy := (forallCells_iff C _).mp hinj y hy
    simp only [beq_iff_eq] at hcx hcy
    rw [hxy] at hcx
    exact cellCode_inj hx.2 hy.2 (hcx.symm.trans hcy)
  -- Step 3: the cells are a subset of a finite product.
  have hfin : C.permCells.Finite := by
    refine (Set.finite_Iio C.cs.permutation.columns.size |>.prod
      (Set.finite_Iio C.usable)).subset ?_
    intro x hx
    exact ⟨hx.1, hx.2⟩
  refine ⟨(hfin.injOn_iff_bijOn_of_mapsTo hM).mp hI, hδ, ?_, ?_⟩
  -- Step 5.
  · intro i hi0 hi
    simp only [cosetsDisjoint, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      decide_eq_true_eq] at hcos
    rcases hcos i hi with h0 | hne
    · omega
    · rw [powTwoPow_eq] at hne
      rwa [Circuit.n, mul_comm, pow_mul]
  -- Step 6.
  · intro col hcol
    simp only [noSelectorColumn, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hsel
    exact hsel col (Array.mem_def.mp hcol)

end KeyCheck

/-! ### The checker -/

/-- **The key checker of T9**: the four parts, one per condition of `KeyOf` about the circuit:
    `SelectorsLinear` (`KeyCheck.selectorsLinear`), `QueriesConsistent`
    (`KeyCheck.queriesConsistent`), `LookupSelectorsBoolean` (`KeyCheck.lookupSelectorsBoolean`),
    `PermutationOk` (`KeyCheck.permutationOk`). Computable: it reads the constraint system, the
    fixed columns on the `n` rows, `σ` on the usable cells, `δ` and `k`. -/
def keyCheck {p : ℕ} [Fact (Nat.Prime p)] (C : Circuit (Fr p)) : Bool :=
  KeyCheck.selectorsLinear C && KeyCheck.queriesConsistent C.cs &&
    KeyCheck.lookupSelectorsBoolean C && KeyCheck.permutationOk C

/-- **T9, first half: the checker is sound** (`Statements.KeyCheckSound keyCheck`).

    * In words: if `keyCheck` answers `true` on a circuit, then its gates are attached to their
      first simple selector the way the verifier evaluates them, every expression of the
      quotient is readable, every lookup selector is `0` or `1` on every row whatever the
      prover does, and the permutation is well formed (`σ` a bijection of the usable cells,
      `δ ≠ 0`, the cosets disjoint, no selector column in the permutation).
    * Hypotheses: none beyond the answer.
    * Does not say: that `keyCheck` answers `true` on the deployed circuit (the second half,
      `Statements.KeyCheckAccepts`, needs the deployed fixed columns and permutation: chapter
      K); nor anything about the other fields of `KeyOf` (the commitments, the domain, the
      shape, the characteristic bound). It is not vacuous: `Code/KeyCheckExamples.lean` shows
      the checker answers `true` on Core's two example circuits and `false` on circuits that
      break each part.
    * Used by: `Statements.Code` (assembly). -/
theorem keyCheck_sound {p : ℕ} [Fact (Nat.Prime p)] :
    Statements.KeyCheckSound (p := p) keyCheck := by
  -- Split the conjunction; each part has its own lemma.
  intro C h
  simp only [keyCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨(KeyCheck.selectorsLinear_iff C).mp h1, (KeyCheck.queriesConsistent_iff C.cs).mp h2,
    KeyCheck.lookupSelectorsBoolean_sound C h3, KeyCheck.permutationOk_sound C h4⟩

end Midfall.Security
