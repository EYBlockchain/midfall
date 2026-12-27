# B. Gates, trash, `y`, quotient at `x`, linearisation

Status: **proved** (2026-12-27). Every theorem of the layer is proved. `exists_trash_poly` was false
for `n = 0` and now carries `(hn : 0 < n)` (statement change C6, approved 2026-12-27; §7).
Build: `cd formal/security && lake build MidfallSecurity.Piop.Vanishing.Quotient`.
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
| Joint non-vacuity instance | open (layer I) |

### What the assembly will need from this layer (not stated yet, 2026-12-27)

Observations only; no statement exists for these yet, and none was started.

1. **A `PolyEnv` from the extractor, with `Interpolates`.** `vanishing_layer_sound` takes
   `hI : Interpolates env (Cir.tables chal inst w) Cir.n`. The assembly must build `env` from
   `KeyOf` (`Circuit.fixedPoly`), the extracted reps (`extract`, advice) and the instance
   columns (column 1 interpolates `inst`, column 0 is `0`), and prove `hI` with
   `Lagrange.eval_interpolate_at_node`. Advice columns at or past `numAdviceColumns` must get the
   polynomial `0`, because `extract` reads them as `0`.
2. **The verifier's flat list at `x` is this layer's list at `x`.** `linearization_iff` takes
   the values `e j`. Someone has to prove that entry `j` of `Verifier.lean:386` is
   `(gateIdentities ++ perm ++ lookup ++ trashIdentities).get j` evaluated at `x`, with the tags
   being the gates' first simple selectors. The pieces exist (`evaluate_verifierCallbacks_eq`,
   `trash_expressions_eq`, C's `expressions_eq_eval`, D's bridge). Gates still need two things:
   that `readFixedEvals` (simple selectors read as `1`) gives `EvalsTrue (env.eraseSimple cs)`,
   and that a gate's tag is `firstSimple`.
3. **The degree bound `hΔ` of `atMost_badX`.** This needs `natDegree` bounds for `combine`
   (missing: a `natDegree_combine_le`), `gateIdentity`, `trashIdentity`, and C's and D's
   identities, all in terms of the setup length `N` (`Rep.deg`), through
   `natDegree_denotePoly_le` and `natDegree_residual_le`.
4. **Glue that already holds:**
   - `selectorsLinear_of_core` turns `KeyOf.selectors` into `hlin`.
   - `DomainOk.primitive` gives `hω`.
   - C's `VanishesOnDomain` is `ZeroOnRows` by definition (`Iff.rfl`).
   - D's parameter `P` (the polynomial of an expression) can be `denotePoly env`.
5. **C's Lagrange closed form.** C's `Bridge.lean` expects "a separate lemma of layer B" for
   `lagrangeTriple` (`L_0(x)`, `L_u(x)`, `Σ L_r(x)`). No such lemma is in this layer yet.
