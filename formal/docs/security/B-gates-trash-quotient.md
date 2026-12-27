# B. Gates, trash, `y`, quotient at `x`, linearisation

Status: **proved** (2026-12-27). Every theorem of the layer is proved, the assembly glue of §8
(wave 2: B1 to B4) included. `exists_trash_poly` was false for `n = 0` and now carries
`(hn : 0 < n)` (statement change C6, approved 2026-12-27; §7).
Build: `cd formal/security && lake build MidfallSecurity.Piop.Vanishing.Quotient` (it builds `Local`,
`Gates`, `Trash` too).
Source: [research/04](research/04-gates-trash-quotient.md) (paper proofs, hazards, library names).

Files (`formal/security/MidfallSecurity/Piop/Vanishing/`):
`Local.lean` (row tables, `Circuit.tables`, `GatesHold`, `TrashHolds`, `ZeroOnRows`, on Core's
`Circuit`, `Assignment`, `denote`, `instCol`), `Gates.lean`, `Trash.lean`, `Quotient.lean`.

Phase 1 (2026-12-27): the stand-ins `Circuit`, `Assignment`, `Circuit.n`, `Circuit.denote`,
`instTable` of `Local.lean` and the copies of `noSimple`, `linearIn` in `Gates.lean` are gone;
the statements read Core's (`Core/Circuit.lean`, `Core/Relation.lean`, `Core/Key.lean`) under the
same names. The only changed text is `Circuit.tables` (`instTable` → `instCol`, the same
definition: column 0 reads zero, column 1 the public inputs). `Circuit.tables` is defined by this
layer in Core's namespace. Layer B keeps its own `SelectorsLinear` (gates only, any field); Core's
(`Circuit (Fr p)`, also lookups and trash) implies it: `selectorsLinear_of_core`. `GatesHold` and
`TrashHolds` are the fields `gates` and `trash` of Core's `Satisfied`
(`Circuit.Satisfied.gatesHold`, `.trashHolds`); `tables_eval_eq_denote` links `Tables.eval` and
Core's `denote`.

## 1. What the verifier computes

| Step | Lean (`Midfall/Reference/Exec/`) | Rust (`proofs/src/plonk/`) |
|---|---|---|
| Gate value: first simple selector's tag, polynomial with simple selectors read as 1 | `Verifier.lean:359-365`, `:737-751` | `mod.rs:524-551`, `verifier.rs:395-412` |
| Trash identity `Σ r^(k-1-i)·C_i - (1-q)·t` | `Trash.lean:169-181` | `trash.rs:58-88` |
| Flat list gates ++ perm ++ lookup ++ trash | `Verifier.lean:386` | `mod.rs:470-608` |
| Powers of `y` (entry `j` of `m` gets `y^(m-1-j)`) | `Linearization.lean:108-112` | `linearization/verifier.rs:73-78` |
| Linearisation query `Σ(1-x^n)(x^(n-1))^i[h_i] + Σ c_s[q_s]` opens at `x` to `-Σ_none` | `Linearization.lean:88-133` | `linearization/verifier.rs:45-104` |

There is no field equation: the quotient check exists only inside the opening (layer E).

## 2. The relation

Gates hold on **all** `n` rows (`GatesHold`); trash constraints hold on every row whose selector is
**exactly 1** (`TrashHoldsOn`; other values leave the row free). Permutation and lookup identities
are handed to C and D as "vanishes on the rows" (`ZeroOnRows`).

## 3. Statements [compiled]

Names in `Midfall.Security.Vanishing`. Read the files for the exact text; the main ones:

- `eval_denotePoly_pow`, `zeroOnRows_denotePoly_iff`: the denoted polynomial at `ω^i` is the row
  value (rotations wrap mod `n`).
- `evaluate_verifierCallbacks_eq`: under `readable` and true arrays, `Expression.evaluate
  (verifierCallbacks …) e = .ok ((denotePoly env e).eval x)`.
- `natDegree_denotePoly_le`: degree `≤ e.degree * D`.
- `gateIdentity`, `SelectorsLinear`, `gateIdentity_eq_denotePoly`, `gateIdentities_zeroOnRows_iff`;
  the mis-verified gate `example` (`[s1·a, s2·a]`).
- `foldl_horner_eq_sum`, `exists_trash_value_iff`, `badTrash`, `atMost_badTrash` (`k - 1`),
  `badTrashAll`, `atMost_badTrashAll` (`max_τ k_τ - 1`), `exists_trash_poly`, `trash_expressions_eq`;
  the non-boolean selector `example`.
- `combine`, `badY`, `atMost_badY` (`m - 1`), `zeroOnRows_combine`, `revFold_eq_sum`.
- `recombine`, `QuotientCheck`, `zeroOnRows_iff_dvd`, `badX`, `atMost_badX` (`n + Δ`),
  `natDegree_residual_le`, `quotientCheck_of_eq`.
- `linearization_iff` (Lemma L), `computeLinearizationCommitment_ok`.
- `identities_vanish_of_check`, `vanishing_layer_sound` (the layer's core).
- The assembly glue (environment of a circuit, degrees, Lagrange triple, the verifier's list at
  `x`): §8.

All of these are **[proved]** (2026-12-27); `exists_trash_poly` with `0 < n` (C6, §7).

## 4-5. Proof sketches (error term; lemmas)

| Theorem | Error | Sketch |
|---|---|---|
| `eval_denotePoly_pow` | 0 | induction on `e`; `eval_comp`, `eval_C`, `eval_X`; `ω^ρ·ω^i = ω^((i+ρ) mod n)` from `IsPrimitiveRoot.pow_eq_one`, `zpow_add₀`. |
| `evaluate_verifierCallbacks_eq` | 0 | induction; `namesQuery` maps `q.index` to `(column, rotation)`; `queryEvalsAt`. |
| `gateIdentity_eq_denotePoly` | 0 | two inductions: `noSimple ⇒` erasing changes nothing; `linearIn s ⇒ P = q_s · P̃` (`comp_X`, `mul_add`). |
| `atMost_badTrash` | `k - 1` | at a violating row `1 - q(a) = 0`, so bad `r` is a root of `Σ C_i(a) Y^(k-1-i) ≠ 0`; `Core.atMost_sum_mul_pow` after `Fin.revPerm` (as `RootCount.card_filter_sum_mul_pow_rev_eq_zero_le`). |
| `exists_trash_poly` | — | `Lagrange.interpolate` of `comp/(1-q)` on the rows; `Lagrange.eval_interpolate_at_node`. |
| `atMost_badY` | `m - 1` | pointwise at one row; same root count as trash. |
| `atMost_badX` | `n + Δ` | `X^n - 1` has `n` roots (`Core.atMost_roots`); residual `≠ 0` by `zeroOnRows_iff_dvd`; `AtMost.union`. `Δ = max(δ·D, n + (ℓ-1)(n-1) + D)`, `D < N`. |
| `linearization_iff` | 0 | `Finset.sum_filter_add_sum_filter_not`, `Finset.sum_fiberwise_of_maps_to`, `linear_combination`. |
| `vanishing_layer_sound` | sum of the three | `identities_vanish_of_check`, `gateIdentities_zeroOnRows_iff`, `claim_of_not_mem_bad`. |

Missing from the libraries: nothing for the algebra; `zeroOnRows_iff_dvd` is the prototype
`security-prototypes/counting-core/RootCount.lean`, copied (it needs Mathlib's
`FieldTheory/KummerExtension` for `X_pow_sub_C_eq_prod`). ArkLib's `Polynomial.ZeroOn` was not
used, to avoid an uncompiled import. The `y` and trash counts use one helper,
`atMost_sum_mul_pow_rev` (`Trash.lean`), Core's `atMost_sum_mul_pow` after `Fin.revPerm`.

Against the papers (GWC19, ePrint 2019/953, read 2026-12-27): Claim 4.6 (2) bounds the bad `a` for
one non-divisible `F_i` by `k`, through the polynomial `Σ_j Y^(j-1) F_j(x)` at a domain point `x`
where `F_i mod Z` does not vanish; `atMost_badY` is the same argument at a row, with the tighter
count `m - 1` (the degree of that polynomial). Claim 4.6 (2) assumes `Z` has distinct linear factors;
here that is `IsPrimitiveRoot ω n` in `zeroOnRows_iff_dvd`, and `atMost_badY` needs no domain
hypothesis because it is stated on the rows directly. No mismatch with a frozen statement.

## 6. What the statements need

- `SelectorsLinear` (SPEC §10.2, `KeyOf.selectors`): without it, the `example` in `Gates.lean`
  (gate `[s1·a, s2·a]`, `s1 = 0`, `s2 = 1`) has a vanishing verifier identity and a non-zero gate.
- `readable` (H2): the verifier reads by query position.
- `IsPrimitiveRoot ω n`, `0 < n`: otherwise rows do not wrap and divisibility fails.
- `x^n ≠ 1` is in `badX`, not a hypothesis (H3: `lIRange` returns 0 there).
- The degree bound `Δ` in `atMost_badX`: without it no count exists (the residual is arbitrary).

## 7. Vacuity

**A corrected statement (C6, 2026-12-27).** `exists_trash_poly` was false for `n = 0`: over `ℚ`,
`ω = 2` is a primitive `0`-th root of unity (`2 ^ l = 1` only for `l = 0`), `TrashHoldsOn env τ 0`
holds vacuously, and the conclusion asks for `t.natDegree < 0`. Statement change C6
(`statement-changes.md`, approved by the owner) added `(hn : 0 < n)`, as `zeroOnRows_iff_dvd` and
`atMost_badX` have; deployed keys have `n ≥ 1`. It is now proved by Lagrange interpolation of
`comp / (1 - q)` on the rows. Nothing else in the layer uses it (it is the converse, for
non-vacuity).

`examples` in the files: the domain count `n = 4` attained in `ZMod 17`; the `y` bound `1` attained;
a non-boolean selector row unconstrained; the mis-verified gate. Still owed: a joint instance of all
hypotheses of `vanishing_layer_sound` (layer I's toy circuit).

## Work breakdown

| Lemma / group | Status (2026-12-27) |
|---|---|
| Replace `Local` by Core `Circuit`/`denote` | **done** (instance columns agree: `instCol` = old `instTable`) |
| `eval_denotePoly_pow`, `zeroOnRows_denotePoly_iff` | **done** |
| `evaluate_verifierCallbacks_eq`, `trash_expressions_eq` | **done** |
| `natDegree_denotePoly_le` | **done** |
| Gates: `gateIdentity_eq_denotePoly`, iff, example | **done** |
| Trash: Horner, value iff, counts | **done** |
| Trash: interpolation `exists_trash_poly` | **done** with `0 < n` (C6, §7) |
| `y`: count, converse, `revFold_eq_sum` | **done** |
| `x`: divisibility, count, residual degree, converse | **done** |
| `linearization_iff` | **done** |
| `computeLinearizationCommitment_ok` (grouped fold) | **done** |
| `vanishing_layer_sound` | **done** |
| Assembly glue §8 (B1 to B4) | **done** (wave 2) |
| Joint non-vacuity instance | open (layer I) |

## 8. Assembly glue (wave 2, 2026-12-27)

New declarations only; no frozen statement changes. Status of each item: see the table at the end
of this section.

**B1. The polynomial environment of a circuit** (`Gates.lean`, section "The environment of a
circuit"). `Circuit.polyEnv C chal inst adv` has `ω = C.ω`, fixed column `c` the key's
`C.fixedPoly c`, advice column `c` the polynomial `adv c` for `c < numAdviceColumns` and `0` past
it (`extract` reads those as `0`), instance column `c` the interpolation `instPoly C inst c` of
`instCol inst c` on the rows (column 0 is then `0`, column 1 interpolates the public inputs),
challenge `i` the value `chal.getD i 0`. `interpolates_polyEnv` proves
`Interpolates (C.polyEnv chal inst adv) (C.tables chal inst w) C.n` when `adv` interpolates the
advice of `w` and `w` reads `0` past the advice columns; `extractEnv` (advice from Core's
`Reps.poly`) and `interpolates_extractEnv`, `interpolates_extractEnv_of_keyOf` are the case
`w = extract …`. For layer C: `PolyEnv.colPoly env col` (the polynomial of a column by its
kind) and `eval_colPoly_pow` (on row `r`, it is Core's `C.cell inst w (j, r)` for the `j`-th
permutation column); the sigma polynomials are Core's `C.sigmaPoly`. For layer D: the parameter
`P` is `denotePoly env`, whose row values are `eval_denotePoly_pow`.

**B2. Degrees** (`Quotient.lean`, section "Degrees"). `natDegree_combine_le` (a combination of
polynomials of degree `≤ Δ` has degree `≤ Δ`), `natDegree_gateIdentity_le`
(`≤ D + P.degree · D`), `natDegree_trashIdentity_le`, `natDegree_polyEnv_le` (the columns of
`C.polyEnv` have degree `≤ D` when `n ≤ D + 1` and `adv` does), and
`natDegree_residual_combine_le`, which gives the `hΔ` of `atMost_badX` for `N = combine I y`.

**B3. The Lagrange triple** (`Quotient.lean`, section "The Lagrange values"). `eval_basis_of_pow_ne_one`:
for a primitive `n`-th root `ω` and `x ^ n ≠ 1`, the Lagrange basis polynomial of row `i` takes at
`x` the value `(x^n - 1) · n⁻¹ · ω^i / (x - ω^i)`. `lagrangeTriple_eq_basis`: under `DomainOk`,
with `b` blinding factors and `b + 1 < 2^k`, `lagrangeTriple vk x (x^(2^k))` is `.ok` of
`(L_{n-(b+1)}(x), Σ_{r ∈ [n-b, n)} L_r(x), L_0(x))`, the three hypotheses `hlLast`, `hlBlind`,
`hl0` of C's `expressions_eq_eval` (C's `lag ω n r` is `Lagrange.basis (range n) (ω^·) r` by
definition).

**B4. The verifier's flat list at `x` is this layer's list at `x`** (`Quotient.lean`, section
"The verifier's list at `x`"). The cut, each lemma at most about 150 lines:

1. `foldEntry qs (tag, e)`: `qs s · e` for tag `some s`, `e` for `none` (the folded entry of
   `linearization_iff`). `EntriesTrue qs x es I`: `List.Forall₂` of "`foldEntry qs` of the entry is
   the polynomial at `x`".
2. `sum_foldEntry_eq_eval_combine`: under `EntriesTrue`, `Σ_j y^(m-1-j) · foldEntry qs es_j` is
   `(combine I y)(x)`.
3. `quotientCheck_of_linearization`: the linearisation equation of `linearization_iff` for the
   entries `es`, with `EntriesTrue` and limb values `(h i)(x)`, is `QuotientCheck n (combine I y) h x`.
4. Gates. `gateEntries env cs x`: per gate, per polynomial, the tag `(firstSimple g).map index` and
   the value of the polynomial with simple selectors read as `1`. `firstSimple_index_eq_head`: the
   verifier's tag (head of the filtered simple selectors) is `firstSimple`.
   `evalsTrue_eraseSimple`: arrays that hold `1` at the simple-selector fixed queries (what
   `readFixedEvals` produces) and true values elsewhere are `EvalsTrue (env.eraseSimple cs)`.
   `refGates_eq_gateEntries`: with such arrays and readable gates, the Reference's gate walk
   (`refGates`, word for word the `gateTerms` of `Verifier.lean:356-365`) returns `gateEntries`.
   `gateEntries_true`: `EntriesTrue (fun s => (env.fixed s)(x)) x (gateEntries env cs x)
   (gateIdentities env cs)`.
5. Trash. `trashIdentity_eraseSimple`: a trash argument that queries no simple selector (Core's
   `SelectorsLinear`, third conjunct) has the same identity with the simple selectors erased.
   `trash_expressions_eq_identity`: with the erased arrays and `ev.trashEval = t(x)`, the
   Reference's `Trash.expressions` is `.ok #[(trashIdentity env τ r t)(x)]`. `trash_flatMap_eq`:
   the values of all trash arguments, in order, are `(trashIdentities env cs r t).map (eval x)`.
6. The whole list. `identityEntries`: the gate entries, then the permutation, lookup and trash
   identities at `x`, untagged; `identityEntries_true`: they are true for
   `gateIdentities env cs ++ perm ++ lookup ++ trashIdentities env cs r t`.
   `partiallyEvaluateIdentities_run`: for one proof, the Reference's function step after step (a
   copy of the main package's `identities_run`, see the notes below).
   `partiallyEvaluateIdentities_eq`: with the Lagrange triple, the gates and trash as above, and
   **the permutation and lookup values as hypotheses** (`Permutation.expressions … = .ok
   (perm.map (eval x))`, each `Logup.expressions … = .ok`, their concatenation
   `lookup.map (eval x)`: layers C and D prove these), the Reference's
   `partiallyEvaluateIdentities` returns `.ok` of `identityEntries`.

Not in B4: that `readFixedEvals` returns arrays of the form of `evalsTrue_eraseSimple` (the
transcript and the insertion, layer A: `fixedEvalsOf` of `Abstract/Formulas.lean`), the values
`qs s` of the selector commitments and of the limbs (layer E), and the permutation and lookup
values (C's `expressions_eq_eval`, D's bridge).

### Status of §8 (2026-12-27)

| Item | Declarations | Status |
|---|---|---|
| B1 | `instPoly`, `Circuit.polyEnv`, `interpolates_polyEnv`, `PolyEnv.colPoly`, `eval_colPoly_pow`, `extractEnv`, `interpolates_extractEnv`, `interpolates_extractEnv_of_keyOf` (`Gates.lean`) | **proved** |
| B2 | `natDegree_combine_le`, `natDegree_residual_combine_le`, `natDegree_gateIdentity_le`, `natDegree_gateIdentities_le`, `natDegree_trashIdentity_le`, `natDegree_trashIdentities_le`, `natDegree_interpolate_le`, `natDegree_polyEnv_le` | **proved** |
| B3 | `eval_basis_of_pow_ne_one`, `rowRootT_eq`, `lagrangeTriple_eq_values`, `lagrangeTriple_eq_basis` | **proved** |
| B4.1-3 | `foldEntry`, `EntriesTrue`, `sum_foldEntry_eq_eval_combine`, `quotientCheck_of_linearization` | **proved** |
| B4.4 gates | `gateEntries`, `firstSimple_index_eq_head`, `evalsTrue_eraseSimple`, `refGates_eq_gateEntries`, `gateEntries_true` | **proved** |
| B4.5 trash | `trashIdentity_eraseSimple`, `trash_expressions_eq_erase`, `trash_expressions_eq_identity`, `trash_flatMap_eq` | **proved** |
| B4.6 whole list | `identityEntries`, `identityEntries_true`, `partiallyEvaluateIdentities_run`, `partiallyEvaluateIdentities_eq` | **proved** |

Notes.
- `lagrangeTriple_eq_values` copies the proof of the main package's `Entry.lagrangeTriple_eq`,
  which is stated at the deployed curve's scalar field `Fr r` only; ours is for every prime `p`.
- `partiallyEvaluateIdentities_run` copies `identities_run`
  (`Proofs/Algebra/Stages/QuotientV/Identities.lean`) instead of importing it: on 2026-12-27 the
  built file of that module (and of `Proofs/Quotient/Correct`, `Stages/Quotient/PermSizes`,
  `Stages/QuotientQueries`) is older than its source (`lake build --no-build` reports it
  out of date, with logged failures), and its built `identities_parts` is the statement before
  `partiallyEvaluateIdentitiesVia`. Rebuilding it was out of scope.
- `lagrangeTriple_eq_basis` needs `x ^ n ≠ 1`; on a row the Reference's Lagrange values are all
  `0` (`lIRange`), the basis polynomials `0` or `1`. `badX` contains the rows.
- The trash identities in `vanishing_layer_sound` are those of `env`; the verifier reads the
  simple-selector columns as `1` (the erased environment). They agree because Core's
  `SelectorsLinear` forbids simple selectors in trash arguments (`trashIdentity_eraseSimple`).

What is left for the assembly (other layers): that `readFixedEvals` returns arrays of the form of
`evalsTrue_eraseSimple` (layer A, `fixedEvalsOf`); the opening of the linear commitment, the
values `qs s` and the limbs, the trash openings `hte` (layer E); `hperm` (C's
`expressions_eq_eval`, still `sorry` in C); `hchunk`, `hlk`, `hlookup` (D's bridge).

