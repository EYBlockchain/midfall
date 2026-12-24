# B. Gates, trash, `y`, quotient at `x`, linearisation

Status: **crude skeleton** (2026-12-24). The statements compile against the Reference at `41295e8a`
(`cd formal/security && lake build MidfallSecurity.Piop.Vanishing.Quotient`). Every proof is
`sorry` except `identities_vanish_of_check` **[proved]** and four small `example`s by `decide`.
Source: [research/04](research/04-gates-trash-quotient.md) (paper proofs, hazards, library names).

Files (`formal/security/MidfallSecurity/Piop/Vanishing/`):
`Local.lean` (stand-ins for Core's `Circuit`, `Assignment`, `denote`; **to be replaced**),
`Gates.lean`, `Trash.lean`, `Quotient.lean`.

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
- `identities_vanish_of_check` **[proved]**, `vanishing_layer_sound` (the layer's core).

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

Missing from the libraries: nothing for the algebra; `zeroOnRows_iff_dvd` is proved in the
prototype `security-prototypes/counting-core/RootCount.lean`. ArkLib's `Polynomial.ZeroOn` was not
used, to avoid an uncompiled import.

## 6. What the statements need

- `SelectorsLinear` (SPEC §10.2, `KeyOf.selectors`): without it, the `example` in `Gates.lean`
  (gate `[s1·a, s2·a]`, `s1 = 0`, `s2 = 1`) has a vanishing verifier identity and a non-zero gate.
- `readable` (H2): the verifier reads by query position.
- `IsPrimitiveRoot ω n`, `0 < n`: otherwise rows do not wrap and divisibility fails.
- `x^n ≠ 1` is in `badX`, not a hypothesis (H3: `lIRange` returns 0 there).
- The degree bound `Δ` in `atMost_badX`: without it no count exists (the residual is arbitrary).

## 7. Vacuity

`examples` in the files: the domain count `n = 4` attained in `ZMod 17`; the `y` bound `1` attained;
a non-boolean selector row unconstrained; the mis-verified gate. Still owed: a joint instance of all
hypotheses of `vanishing_layer_sound` (layer I's toy circuit).

## Work breakdown

| Lemma / group | Lean lines | Difficulty | Depends on | Risk |
|---|---|---|---|---|
| Replace `Local` by Core `Circuit`/`denote` | 30 | easy | Core | instance-column convention |
| `eval_denotePoly_pow`, `zeroOnRows_denotePoly_iff` | 80 | medium | — | `zpow` and `Int.emod` |
| `evaluate_verifierCallbacks_eq`, `trash_expressions_eq` | 120 | medium | `readable` | `Except` bookkeeping |
| `natDegree_denotePoly_le` | 40 | easy | — | low |
| Gates: `gateIdentity_eq_denotePoly`, iff, example | 120 | medium | `SelectorsLinear` | low |
| Trash: Horner, value iff, counts, interpolation | 150 | medium | Core `Count` | low |
| `y`: count, converse, `revFold_eq_sum` | 80 | easy | Core `Count` | low |
| `x`: divisibility, count, residual degree, converse | 100 | easy | prototype `RootCount` | low |
| `linearization_iff` | 60 | medium | — | low |
| `computeLinearizationCommitment_ok` (grouped fold) | 150 | medium-hard | `groupedAdd` | list invariants |
| `vanishing_layer_sound` | 60 | easy | all above | low |
| Joint non-vacuity instance | 80 | medium | layer I | toy key |
