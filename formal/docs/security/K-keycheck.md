# K. The key checker (T9)

Status: written and proved on 2026-12-27 (wave 2, task W6.1 of [DELEGATION.md](DELEGATION.md)
phase 6). Files: `formal/security/MidfallSecurity/Code/KeyCheck.lean` (the checker and its
soundness) and `Code/KeyCheckExamples.lean` (non-vacuity). Build:
`cd formal/security && lake build MidfallSecurity.Code.KeyCheckExamples` (imports the other).
No `sorry`, no `native_decide`; `#print axioms` of every theorem below: `propext`,
`Classical.choice`, `Quot.sound`. Freeze check: OK (only added items).

T9 (SECURITY-SPEC §7.8) has two halves. `Statements.KeyCheckSound check`: a Boolean checker
whose answer `true` implies the four conditions of `KeyOf` that are about the circuit alone.
`Statements.KeyCheckAccepts check C`: the checker answers `true` on the deployed circuit. The
first half is **proved** (`keyCheck_sound`). The second is **half run**: every part of the checker
that reads only the constraint system answers `true` on both deployed Nightfall keys (§5.1); the
two parts that read the fixed columns and the permutation need data that the verifying key does
not carry (§5.2 to §5.6).

## 1. What is checked, and why

| Condition (`Core/Key.lean`) | Why soundness needs it | Part of `keyCheck` | Exact? |
|---|---|---|---|
| `SelectorsLinear` | the verifier evaluates a gate as its first simple selector times the gate with selectors read as 1 (SPEC §10.2) | `KeyCheck.selectorsLinear`: the predicate, gate by gate, lookup by lookup, trash argument by trash argument | yes (`selectorsLinear_iff`) |
| `QueriesConsistent` | the verifier reads an evaluation by the query's position, the relation by its column and rotation (research 01, D12) | `KeyCheck.queriesConsistent`: `(quotientPolys cs).all (·.readable cs)` | yes (`queriesConsistent_iff`) |
| `LookupSelectorsBoolean` | LogUp proves membership only where the selector is exactly 1; another value lets a prover cancel a non-member (SPEC §10.4) | `KeyCheck.lookupSelectorsBoolean`: each lookup selector is `fixedOnly` (no advice, instance or challenge node), and its value from the fixed columns is 0 or 1 on each of the `n` rows | sufficient only |
| `PermutationOk` | the grand product proves copy constraints only if `σ` permutes the usable cells and the labels `δ^j·ω^r` are distinct (chapter C, research 02 §3) | `KeyCheck.permutationOk`: `σ` maps the usable cells into themselves; an array built from `σ` undoes it there; `δ ≠ 0`; `(δ^n)^i ≠ 1` for `0 < i <` columns; no permutation column holds a simple selector | sufficient (the converse is true but not proved) |

`LookupSelectorsBoolean` quantifies over all challenges, public inputs and assignments, so it is
not decidable as stated. The syntactic condition `fixedOnly` makes the selector's value a
function of the row and the fixed columns (`denote_fixedOnly`), and the values on the `n` rows are
then finitely many. Without it a check on one assignment says nothing: a selector `a · s` with `a`
an advice query is `0` on the zero assignment and `2` when the prover writes `a = 2`. The part
rejects some boolean selectors (`0 · a`, for one); key generation makes fixed-column selectors, so
this costs nothing on real keys (§5.1).

## 2. Statements [compiled]

```lean
def keyCheck {p : ℕ} [Fact (Nat.Prime p)] (C : Circuit (Fr p)) : Bool :=
  KeyCheck.selectorsLinear C && KeyCheck.queriesConsistent C.cs &&
    KeyCheck.lookupSelectorsBoolean C && KeyCheck.permutationOk C

theorem keyCheck_sound {p : ℕ} [Fact (Nat.Prime p)] :
    Statements.KeyCheckSound (p := p) keyCheck

theorem KeyCheck.selectorsLinear_iff (C : Circuit (Fr p)) :
    selectorsLinear C = true ↔ SelectorsLinear C
theorem KeyCheck.queriesConsistent_iff (cs : ConstraintSystem (Fr p)) :
    queriesConsistent cs = true ↔ QueriesConsistent cs
theorem KeyCheck.lookupSelectorsBoolean_sound [Fact (Nat.Prime p)] (C : Circuit (Fr p))
    (h : lookupSelectorsBoolean C = true) : LookupSelectorsBoolean C
theorem KeyCheck.permutationOk_sound [Fact (Nat.Prime p)] (C : Circuit (Fr p))
    (h : permutationOk C = true) : PermutationOk C
```

## 3. Proofs in prose

* **Parts 1 and 2.** Each `all` over an array's list is a bounded quantifier (`List.all_eq_true`,
  `Array.mem_def`). The one step that is not a rewrite is the `match` on the gate's first simple
  selector, split by cases (`gatePolyOk_iff`).
* **Part 3.** Induction on the expression: a `fixedOnly` expression has the same value under any
  challenges, public inputs and assignment (`denote_fixedOnly`). The part computes the value under
  the empty ones (`fixedValue`) on each row `i < n`, which is then the value under all of them.
* **Part 4.** (1) `MapsTo` is the first test. (2) Number the cells `code (j, r) = r + j·u`
  (`u` the number of usable rows), injective on cells (`cellCode_inj`: remainder and quotient by
  `u`). The second test is `inv[code (σ x)] = code x` on every cell, for the array `inv`
  that `sigmaInverse` builds; then `σ x = σ y` gives `code x = code y`, so `x = y`. How the array
  is built does not enter the proof: any array passing the test is a certificate, and a
  bijection always passes with the array built. (3) An injective map of a finite set into itself
  is a bijection (`Set.Finite.injOn_iff_bijOn_of_mapsTo`). (4) `δ^n` is `k` squarings
  (`powTwoPow_eq`), and `δ^(i·n) = (δ^n)^i`.

Note on the labels: Core's `PermutationOk` asks for disjoint cosets (`δ^(i·n) ≠ 1`), not directly
for distinct labels. With `ω` of order `n` (`DomainOk`, a condition on the key, not on the
circuit, and not checked here) the two are the same; chapter C proves the step
(`cellLabel_injective`).

## 4. Non-vacuity (task K3) and kernel costs

A checker that always answers `false` satisfies the first half. `Code/KeyCheckExamples.lean` rules
it out, and shows each part can fail:

| Theorem | Circuit | Answer | What it exercises |
|---|---|---|---|
| `keyCheck_tiny` | Core's `tiny p`, every prime `p` (by `simp`) | `true` | nothing but `δ ≠ 0` |
| `keyCheck_tiny_five` | `tiny 5` (by `decide`) | `true` | the same, by evaluation |
| `keyCheck_small` | Core's `small` over `Fr 17` (by `decide`) | `true` | a lookup with a fixed selector, three queries, two columns swapped by `σ`, `3^4 ≠ 1` |
| `keyCheck_wide` | `wide` over `Fr 97`, 16 rows, `δ = 5` | `true` | a gate `s · a₀` with a simple selector, a lookup selector that varies with the row, `σ` one cycle through the 16 usable cells |
| `keyCheck_wideBadGate` | gate `a₀` under the selector | `false` | part 1 |
| `keyCheck_wideBadQuery` | a query index naming another column | `false` | part 2 |
| `keyCheck_wideAdviceSelector` | lookup selector `a₀` (part 2 accepts) | `false` | part 3, syntactic test |
| `keyCheck_wideNotBoolean` | lookup selector `2` on row 3 | `false` | part 3, values |
| `keyCheck_wideNotInjective` | `σ` constant (`sigmaMaps` accepts) | `false` | part 4, `sigmaInjective` |
| `keyCheck_wideCosetClash` | `δ = ω` | `false` | part 4, `cosetsDisjoint` |
| `keyCheck_wideSelectorCopied` | the selector column in the permutation | `false` | part 4, `noSelectorColumn` |

`wide_keyOfConditions` derives the four conditions on `wide` from `keyCheck_wide` and
`keyCheck_sound`: the route the deployed circuit is to take.

**Kernel cost.** All eleven `decide` checks together: 344 ms of tactic time and 143 ms of kernel
type checking (`-Dprofiler=true`); the module, imports included, 14 s wall, 2.8 GB max RSS (the
imports alone take about 1.5 GB). The costliest single check (`keyCheck_wide`) is under 80 ms.

Remark on `small`: `small.cs.blindingFactors` faults (its lookup's only input is a constant, of
degree 0: the panic at `logup.rs:237`), so `Circuit.blinding small = 0` and `small` has 3 usable
rows. `KeyShape.blinding` would exclude this key; `keyCheck` does not read it. `wide` has
blinding factors that compute (7, so 8 usable rows of 16).

## 5. The deployed circuit (task K4)

### 5.1 What the constraint system already says

The parts that read only the constraint system, `k` and `δ` were run (interpreted, a scratch file
importing `Corpus` of `test/corpus`) on the two deployed Nightfall keys,
`.toolchain/nightfall-key` and `.toolchain/nightfall-key-b64` (block sizes 8 and 64), with
`δ = frDelta` (`Spec/Assumptions/TwoAdicity.lean`) and `k = 21`:

| Part | Block size 8 | Block size 64 |
|---|---|---|
| 1. `selectorsLinear` (11 gates, 2 lookups, 1 trash argument) | `true` | `true` |
| 2. `queriesConsistent` | `true` | `true` |
| 3. syntactic: both lookup selectors `fixedOnly` | `true` (fixed column 17 at rotation 0; the constant 1) | `true` (the same) |
| 3. values of the constant selector `1` | boolean | boolean |
| 4. `δ ≠ 0`, `cosetsDisjoint` (18 columns, `n = 2^21`), `noSelectorColumn` | `true` | `true` |

So for these keys `SelectorsLinear` and `QueriesConsistent` hold (by `selectorsLinear_iff` and
`queriesConsistent_iff`, as far as one trusts the compiled reader and the interpreter), and what
is left of T9's second half is two questions on data: is fixed column 17 equal to 0 or 1 on each
of the 2,097,152 rows, and does `σ` permute the 18 × 2,097,142 = 37,748,556 usable cells.

### 5.2 What is missing, and where it is

The verifying key holds the fixed columns and `σ` only as commitments (`KeyOf.fixed`,
`KeyOf.sigma`); the key contract holds the same commitments. The values are made by key
generation at the pin `33281c58`:

* the fixed columns: `proofs/src/plonk/keygen.rs:257-283` (`keygen_vk`): the circuit's assigned
  fixed columns, then the selector columns of `directly_convert_selectors_to_fixed`; rows outside
  `0..n - (b + 1)` are never assigned (`:130`) and stay `0`;
* `σ`: `proofs/src/plonk/permutation/keygen.rs:31-104`: `mapping` starts as the identity on all
  `n` rows of every column and is changed only by swaps in `copy`, which key generation calls only
  on usable rows (`proofs/src/plonk/keygen.rs:150`); `build_vk` (`:141-190`) turns it into the
  labels `δ^j'·ω^r'` that the sigma commitments commit to.

Both are also in the **proving key file** that the prover uses: `ProvingKey::write`
(`proofs/src/plonk/mod.rs:382-387`) writes the verifying key, then `fixed_values` (every fixed
column, selectors included, in row order) and `permutation.permutations` (for each permutation
column and row, the label of `σ(j, r)`; `permutation.rs:165-168`). Each list is a `u32`
big-endian count, then per column a `u32` big-endian length and the values by
`SerdeObject::write_raw` (`poly/mod.rs:324-330`, `utils/helpers.rs:146-156`). The Rust fields are
`pub(crate)`, so an exporter outside the crate reads these bytes itself, after
`VerifyingKey::read`, with the public `SerdeObject::read_raw`. No change to the Rust code is
needed, as for `corpus/nightfall-key`.

### 5.3 The data to export

Next to `vk.json` and `cs.json` in the key's directory (the format of `corpus/pin-outputs`):

| File | Content | Size at `k = 21` |
|---|---|---|
| `fixed_values.bin` | 27 columns × `n` values, column-major, each 32 bytes big-endian canonical (below `r`) | 1.8 GB (only column 17 is read by `keyCheck`: 67 MB) |
| `permutation_mapping.bin` | 18 columns × `n` rows, each `(j', r') = σ(j, r)` as two `u32` big-endian | 302 MB |

`permutation_mapping.bin` can be replaced by the labels (`permutations` of the proving key, 18 × `n`
field elements) if the reader inverts them: compute `δ^j·ω^r` for every cell, map each label back
to its cell, refuse a label with no cell or with two. The inversion then runs in Lean and the
exporter only copies bytes.

### 5.4 The run

A compiled program in the security package (the main package cannot import it), on the pattern of
`test/corpus/DeployedKey.lean`: read the key's directory with `Midfall.Corpus.readCs`, read the two
files, build

```lean
def deployed (cs : ConstraintSystem (Fr r)) (fixedCols : Array (Array (Fr r)))
    (mapping : Array (Array (ℕ × ℕ))) : Circuit (Fr r) :=
  { cs, k := 21, ω := (the key's domain generator), δ := frDelta,
    fixed := fun c i => (fixedCols.getD c #[]).getD i 0,
    σ := fun x => (mapping.getD x.1 #[]).getD x.2 x }
```

and print `keyCheck (deployed …)`. `Fact (Nat.Prime r)` comes from CompPoly
(`Spec/Assumptions/Pairing.lean:56-58`). An answer `true` establishes
`Statements.KeyCheckAccepts keyCheck (deployed …)` by compiled evaluation, the trust of
`DeployedKey.lean`. A kernel check on a literal of this size is out of reach (§5.5).

**Measured cost** (interpreted, `lake env lean`, a synthetic circuit with 18 permutation columns
and 2 lookups, BLS12-381's field; the machine was shared, load 20 to 200, so CPU time is the
measure): at `k = 16` (1.18 million cells) the lookup and permutation parts together took about
4.5 s of CPU over the imports, and 0.5 GB. The cost is linear in the cells (`forallCells` and
`sigmaInverse` are single passes with an array updated in place; `C.usable` is computed once per
part, not once per cell, which made a factor of three). At `k = 21` (32 times more): about
2.5 min of CPU interpreted, less compiled; memory about 0.3 GB for the inverse array, 1.2 GB for
`mapping` as Lean pairs, 0.1 to 3.6 GB for the fixed columns (column 17 only, or all 27).

### 5.5 Kernel cost at scale

The kernel represents an `Array` as a list, so each `setIfInBounds` and `getD` in
`sigmaInverse` and `sigmaInjective` walks the list: in the kernel the permutation part is
quadratic in the cells, and more with the kernel's caches. Measured with `decide +kernel` on
`wide` with `k` raised (two permutation columns, `σ` the swap), max RSS including about 1.5 GB of
imports:

| `k` | usable cells | kernel type checking | max RSS |
|---|---|---|---|
| 4 (`keyCheck_wide`) | 16 | under 80 ms | 2.8 GB (whole module) |
| 6 | 112 | 1.0 s | 3.0 GB |
| 8 | 496 | 34.7 s | 5.8 GB |
| 10 | 2,032 | stopped after 3.5 min of CPU (the machine's swap was full) | — |

The growth is about `m^2.4` in the number of cells `m`. The deployed circuit has 37.7 million: a
kernel check on a literal is out of reach by many orders of magnitude, and the compiled run of
§5.4 is the route, with the trust of `DeployedKey.lean` (the compiler and the reader).

### 5.6 What the run does not show

* That the exported data are the deployed key's. `KeyOf.fixed` and `KeyOf.sigma` say the key's
  commitments are those of the circuit's fixed columns and sigma polynomials. The exporter should
  recompute the 27 + 18 commitments from the exported values with the pin's own
  `commit_lagrange` (`keygen.rs:283`) and the setup in Lagrange form for `k = 21` (from the
  402 MB setup file; 45 multi-scalar multiplications of size `2^21`, not the 750 GB of a full key
  generation), and compare them with the key contract's, as `corpus/nightfall-key` compares the
  digest. That comparison is a Rust run, trusted, not a theorem.
* The other fields of `KeyOf` (domain, degree, shape, characteristic bound): other statements.

## 6. Findings

* **The deployed constraint systems pass every part that does not need the data** (§5.1), for
  both block sizes. *Found by:* running the parts on `readCs` of the two key directories.
* **Core's example `small` has a key whose blinding factors fault** (§4 remark), so its usable
  rows (3) are not those Rust would use. Harmless for the examples of `Core/Examples.lean`, which
  do not claim `KeyShape`; Core may want a non-constant lookup input there. *Found by:* evaluating
  `small.usable` while sizing the permutation check (`#eval`).
* The second lookup of both deployed keys has the selector `Constant(1)`: boolean, so it passes
  part 3; it is active on every row, blinding rows included. Whether that matters to the LogUp
  relation's rows is layer D's question, not T9's. *Found by:* the run of §5.1.

## Work breakdown

| Task | Lean lines | Status (2026-12-27) |
|---|---|---|
| K1. `keyCheck`, one part per condition, computable | 180 | done |
| K2. `keyCheck_sound` and the four part lemmas (two exact) | 150 | done, no `sorry` |
| K3. `keyCheck` on `tiny`, `small` (and `wide`) by `decide`; seven rejections | 250 | done; kernel cost under 0.5 s in all |
| K4. What the deployed run needs; data shape | this chapter | written; cs-only parts run on both deployed keys (`true`) |
| O6.2. Export `fixed_values.bin` and `permutation_mapping.bin` (Rust, outside the crate) and run the compiled checker | — | open: needs the owner (which circuits, where the proving keys live) |
| Converse of part 4 (a bijection passes), if wanted | 60 | open, not needed by T9 |
