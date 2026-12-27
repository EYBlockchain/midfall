# D. The LogUp lookup argument

Status: skeleton of 2026-12-24, every proof done on 2026-12-27 (no `sorry` in the layer). Files in
`formal/security/MidfallSecurity/Piop/Logup/`: `Local.lean` (two counting facts on Core's
`AtMost`; the stand-in was removed), `Core.lean` (algebraic core, with `exists_bad_finset`),
`Sound.lean` (rows, bad sets, soundness), `Bridge.lean` (the Reference's values at `x`, and the
chunks as fibres of `chunkPos`). All four build with
`lake build MidfallSecurity.Piop.Logup.{Local,Core,Sound,Bridge}`. Research: R/03, prototype
`formal/security-prototypes/logup-core/LogUpCore.lean` (most `sorry` below have a proved
counterpart there).

## 1. What the verifier computes

`Logup.expressions` (`Midfall/Reference/Exec/Logup.lean:255-296`; Rust `proofs/src/plonk/logup.rs:400-482`)
returns, per lookup, `[boundary] ++ [helper_c for each chunk] ++ [accumulator]` at `x`:
`(l0 + lLast)·Z(x)`; `h_c(x)·∏(f_j(x)+β) − Σ_j ∏_{k≠j}(f_k(x)+β)`;
`((Z(ωx) − Z(x) − s(x)·Σ_c h_c(x))·(t(x)+β) + m(x))·(1 − lLast − lBlind)`. It inverts each
`f_j(x)+β` and panics at `logup.rs:460` when one is zero. `lookup_run`
(`Midfall/Proofs/Algebra/Stages/QuotientV/Lookup.lean:369`, proved) says the values are the
inversion-free `lookupVals` (`Stages/Quotient.lean:203`) or that panic, exactly on `ZeroDen`.

## 2. The relation

On every usable row with selector `1`, every input tuple equals the table tuple of some usable row
(`LookupSatisfied`, matching SPEC §5.4 `Satisfied.lookup`). Rows `u` (last) and blinding rows are on
neither side; there is no table selector.

## 3. Statements (all `[compiled]`; all `[proved]` since 2026-12-27)

Added on 2026-12-27, all proved: `exists_bad_finset` (Core), `netWeight_ne_of_not_mem_finset`,
`atMost_rowIdentities_of_netWeight_ne`, `exists_multiplicities_sum` (Sound),
`othersSum_map_eq_sum`, `chunkPos`, `chunks_fibres`, `rustChunks_go_flatten`,
`chunkByDegree_flatten`, `chunkByDegree_fibres`, `chunk_prod_othersSum` (Bridge).
`rowIdentities_exists` does not use its hypotheses `hu` and `hchar` (the multiplicities are not
normalised); the frozen statement keeps them. Against Haböck 2022/1530: Lemma 4 (uniqueness of
fractional decompositions, any field, arbitrary weights) is `netWeight_eq_of_crossPoly_eq_zero`;
Lemma 5's condition "characteristic above the number of looked-up values" is
`CountsInject K (u * #ι)`; the paper's sequences have one length, ours need not. No mismatch with
a frozen statement.

`Core.lean` `[proved]`: `eval_neg_logNum`, `map_logNum`, `crossPoly`, `eval_crossPoly`,
`natDegree_crossPoly_le`, `netWeight_eq_of_crossPoly_eq_zero` (core: zero multiplied-out polynomial
⟹ equal net weight at every value, weights arbitrary), `atMost_eval_crossPoly_eq_zero`
(`#S + #T − 1` roots), `eval_crossPoly_eq_zero_iff`.

`Sound.lean`:

```lean
def CountsInject (K) [AddGroupWithOne K] (L : ℕ) : Prop := ∀ k, 0 < k → k ≤ L → (k : K) ≠ 0
theorem CountsInject.of_lt (p) [CharP K p] (h : L < p) : CountsInject K L          -- [proved]
theorem crossPoly_char_counterexample :
    crossPoly univ (![0, 0] : Fin 2 → ZMod 2) 1 univ (![1] : Fin 1 → ZMod 2) ![0] = 0
def compress (θ : K) (l : List K) : K := l.foldl (fun acc v => acc * θ + v) 0
theorem atMost_compress_collision (T) (b) (a) (hb : lengths = w) (ha) (hne : ∀ i ∈ T, b i ≠ a) :
    AtMost {θ | ∃ i ∈ T, compress θ (b i) = compress θ a} ((w - 1) * #T)
def badTheta (u) (R : Rows K ι) : Set K := {θ | ¬ LookupSatisfied u R ∧ CompressedSatisfied u R θ}
theorem atMost_badTheta (hw : WidthUniform u w R) : AtMost (badTheta u R) ((w - 1) * u)
structure RowIdentities (u n chunkOf s f t m β h Z) : Prop  -- boundary, helper on all n rows,
                                                            -- accumulator on rows < u
def badBeta (u n chunkOf R θ m) : Set K
  -- {β | compressed relation fails ∧ ∃ h Z, RowIdentities …}
theorem atMost_badBeta (hu : u < n) (hbool : SelectorBoolean u R)
    (hchar : CountsInject K (u * #ι)) : AtMost (badBeta u n chunkOf R θ m) (2 * (u * #ι + u) - 1)
theorem atMost_badBetaVals_zmod (hu) (hbool) : … same bound over ZMod p, no hchar
theorem lookup_sound (hrow : RowIdentities … (compressed R) m β h Z) :
    LookupSatisfied u R ∨ θ ∈ badTheta u R ∨ β ∈ badBeta u n chunkOf R θ m       -- [proved]
theorem lookup_sound_order … : ∃ BadTheta, AtMost … ∧ ∀ θ ∉ BadTheta, ∀ m, ∃ BadBeta, AtMost … ∧
    ∀ β ∉ BadBeta, ∀ h Z, ¬ RowIdentities …                    -- [proved] from the two counts
theorem accumulator_at_table_pole (hp : t i + β = 0) : (acc row i) ↔ m i = 0     -- [proved]
theorem helper_at_double_pole / helper_at_simple_pole
theorem atMost_badBetaWeighted : no selector or characteristic hypothesis, weighted relation
theorem valuesSatisfied_of_weighted (hbool) (hchar)
theorem selector_counterexample (ZMod 11, selectors 1 and −1)
theorem rowIdentities_exists (hbool) (hchar : CountsInject K u) (hsat) :
    ∃ m, ∀ β, no pole on any row → ∃ h Z, RowIdentities …
theorem lookups_sound : all lookups satisfied ∨ θ ∈ ⋃ badTheta ∨ β ∈ ⋃ badBeta  -- [proved]
theorem atMost_iUnion_lookups                                                     -- [proved]
```

Also `[proved]`: `helper_eq_sum_inv`, `sum_eq_zero_of_running_sum`.

`Bridge.lean`: `lookupPolys` (the identities over `(Fr q)[X]`); `lookupVals_eq_map_eval` (values at
`x` = evaluations, given that each read value is the evaluation of its polynomial);
`lookup_block_complete` `[proved]` (no `ZeroDen` ⟹ `Logup.expressions = ok es`,
`es.toList = lookupVals`); `lookup_block_error_iff` `[proved]` (failure ⟺ `ZeroDen`);
`lookup_block_zeroSafe` `[proved]` (zero-safe verifier: always `lookupVals`).

## 4. Proof in prose, with error terms

1. **θ** (`atMost_badTheta`): a violation gives a selected tuple `a*` outside the table. If the
   compressed relation holds, `θ` is a root of some `compressPoly (T i') − compressPoly a*`, non-zero
   (same width) of degree `≤ w − 1`. Error `(w − 1)·u`.
2. **β** (`atMost_badBetaVals`): after a good `θ` some selected compressed input `v*` is no table
   value. Away from the poles, helper rows give `Σ_c h_c = Σ_j 1/(f_j+β)` on selected rows,
   accumulator rows and telescoping give `Σ_sel 1/(β+f) = Σ_{i<u} m_i/(β+t_i)`. The net weight at
   `v*` is a positive count `≤ u·K`, non-zero by `CountsInject`; the merged numerator is non-zero of
   degree `≤ D − 1`, `D ≤ u·K + u` values. Bad: `D` poles plus `D − 1` roots: `2(uK + u) − 1`.
3. **Several lookups**: `θ`, `β` shared; one violated lookup suffices; union bound
   `Σ_ℓ (w_ℓ − 1)·u` and `Σ_ℓ (2(uK_ℓ + u) − 1)`.

## 5. Lean sketch

`atMost_compress_collision`: subset of `⋃ i ∈ T` root sets, Core `atMost_roots_of_natDegree_le`,
`AtMost.biUnion`. `atMost_badBetaVals`: prototype `netWeight_ne_of_not_mem_finset`,
`exists_bad_finset`, `sum_fractions_eq_of_rows` with chunks by `Finset.sum_fiberwise`,
`AtMost.of_subset_finset`. `_zmod`: split on `u·K < p`; else `atMost_of_card_le` with
`ZMod.card`. `rowIdentities_exists`: prototype `exists_multiplicities_sum` gives `m`; `h` the sums
of inverses; `Z` the running sum. `lookupVals_eq_map_eval`: `eval` ring hom through `foldl`,
`List.prod`, `othersSum` (induction).

## 6. What the statements need

* `SelectorBoolean` (`KeyOf.boolean`): without it, `selector_counterexample` (selectors `1, −1`
  cancel; every non-pole `β` is bad).
* `CountsInject K (u·K)` (`KeyOf.char`): without it, `p` copies of one value cancel
  (`crossPoly_char_counterexample`). **Over `ZMod p` it is not needed** (`atMost_badBetaVals_zmod`):
  when it fails the bound exceeds `p`. So `KeyOf.char` can be dropped for `Fr p`.
* `WidthUniform` (a `KeyShape` clause): without it `[0, 1]` and `[1]` compress alike for every `θ`
  (the `example` in `Sound.lean`).
* `u < n`: no wrap-around in the telescoping.
* Completeness needs `¬ ZeroDen` at `x` for `Reference.verify` (cannot be removed:
  `lookup_block_error_iff`); none for the zero-safe verifier.

## 7. Against vacuity

The pole `example` (table pole, `ZMod 7`) shows poles are genuinely bad, so the factor 2 is real.
`rowIdentities_exists` shows the identities are satisfiable when the relation holds.
Prototype examples show `N + M − 1` and `2·#V − 1` attained on small fields.

## Work breakdown

| Item | Lean lines | Difficulty | Depends on | Risk | Status |
|---|---|---|---|---|---|
| `compress*` lemmas, `atMost_compress_collision`, `atMost_badTheta` | 120 | easy | Core `atMost_roots_*` | low | done 2026-12-27 |
| `sum_fractions_eq_of_rows` (chunks), `atMost_badBetaVals`, `_zmod` | 200 | medium | prototype §3, §6 | low | done 2026-12-27 |
| Pole lemmas and examples, char counterexample | 80 | easy | — | low | done 2026-12-27 |
| Weighted count, `valuesSatisfied_of_weighted`, selector counterexample | 120 | easy | the above | low | done 2026-12-27 |
| `rowIdentities_exists` | 200 | medium | prototype `exists_multiplicities_sum` | medium | done 2026-12-27 |
| `lookupVals_eq_map_eval` | 150 | medium | `Quotient.lean` | low | done 2026-12-27 |
| Row reading of `lookupPolys` on the domain, `Rows` from Core's `denote` | 250 | medium | Core `Circuit`, layer B Lagrange facts | medium | open |
| Switch `Local.AtMost` to Core's | 20 | easy | Core `Count` (exists) | low | done 2026-12-27 |
| Chunks = fibres of `chunkOf` for `chunkByDegree` | 100 | medium | `Proofs/Quotient/Chunks.lean` | medium | done 2026-12-27 (`chunkByDegree_fibres`, `chunk_prod_othersSum`, positions in `ℕ`; the passage to `Fin` indices is left to the row reading) |
