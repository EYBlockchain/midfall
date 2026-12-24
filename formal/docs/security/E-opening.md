# E. The multi-point opening and the pairing step

Status: crude skeleton (2026-12-24). Lean: `formal/security/MidfallSecurity/Opening/`
(`Local`, `Pairing`, `Rounds`, `Guard`), all built with `lake build MidfallSecurity.Opening.<File>`.
Every statement below is **[compiled]**; `commit_add` and `commit_C_mul` are **[proved]**, the rest
are `sorry`. Source: [research/05-kzg-multiopen.md](research/05-kzg-multiopen.md) (R/05).

## 1. What the verifier computes

`multiPrepare` (`Midfall/Reference/Exec/Kzg/MultiOpen.lean:389`, Rust `poly/kzg/mod.rs:321-574`)
= `phaseA` (`:297`, squeeze `x1`, `x2`; `constructIntermediateSets`; `buildQ`) then `phaseB`
(`:334`, read `f_com`; squeeze `x3`, cut to 128 bits under `truncatedChallenges`; read `u_i`;
`fEval`, which panics when `x3` is an evaluation point) then `phaseC` (`:351`, squeeze `x4`;
`finalCom`, `vCalc`; read `π`; build `DualMSM {left = π, right = final_com + x3·π − v·g₁}`).
`Reference.verify` then runs `DualMSM.check` (`Kzg/Msm.lean:265`, Rust `kzg/msm.rs:284-308`).
Full table: R/05 §1.2.

## 2. The predicate at stake

Every opening claim `(P_k, z_k, y_k)` (polynomial behind the commitment of query `k`, point,
claimed value) is true: `P_k(z_k) = y_k`. The polynomials come from the algebraic model
(`ExplainedQueries`, degree `< N`, slot by slot, R/05 §5.2).

## 3. Statements (copied from the compiled files)

`Opening/Local.lean` (stand-ins for Core, to be replaced): `commit τ f := gsmul (f.eval τ) P.g₁`;
`SrsOf τ params := params = ParamsVerifierKZG.ofParams P.g₂ (gsmul τ P.g₂)`;
`weight F fc c j := if F.truncatedChallenges then truncate fc.numBits (c ^ j) else c ^ j`;
`batchWeights` (from `powers`/`truncatedPowers`); `batchErr F fc n` (SPEC §5.3, a defined number);
`fibreMax f := ⨆ b, Set.ncard (f ⁻¹' {b})`; `x3Of F fc x3raw`; `batchWeights_getD` [compiled].

`Opening/Pairing.lean`:

```lean
def GuardHolds (τ : Fr p) (g : DualMSM (Fr p) G₁ G₂ Gₜ) : Prop :=
  gsmul τ g.left.eval = g.right.eval
theorem check_iff (τ) (params) (hsrs : SrsOf τ params) (g) :
    DualMSM.check g params = true ↔ GuardHolds τ g                                  -- [compiled]
theorem commit_add  : commit τ (f + g) = commit τ f * commit τ g                     -- [proved]
theorem commit_C_mul : commit τ (C a * f) = gsmul a (commit τ f)                     -- [proved]
theorem commit_eq_iff : commit τ f = commit τ g ↔ f.eval τ = g.eval τ                -- [compiled]
theorem residual_dichotomy (hL : g.left.eval = commit τ Lp) (hR : g.right.eval = commit τ Rp)
    (hdegL : Lp.natDegree < N) (hdegR : Rp.natDegree ≤ N) (hg : GuardHolds τ g) :
    X * Lp - Rp = 0 ∨ (X * Lp - Rp ≠ 0 ∧ (X * Lp - Rp).eval τ = 0 ∧ (X * Lp - Rp).natDegree ≤ N)
```

`Opening/Rounds.lean`: `Grouped p` (sets `pts i`, polynomials `poly i j`, values `val i j z`);
`q`, `r` (Lagrange interpolant), `fEval`, `G`, `fin`, `v`, `residual`; bad sets and counts:

| Challenge | Bad set (fixed before) | Count, [compiled] |
|---|---|---|
| `x1` | `bad1 F fc` (Γ) | `atMost_bad1 : AtMost (Γ.bad1 F fc) (∑ i, (Γ.pts i).card * batchErr F fc (Γ.n i))` |
| `x2` | `bad2 w1` (Γ, `x1`) | `atMost_bad2 : AtMost (Γ.bad2 w1) (Γ.allPts.card * (Γ.m - 1))` |
| `x3` raw | `bad3 F fc w1 x2 f` (Γ, `x1`, `x2`, `f`) | `atMost_bad3 : AtMost … ((Γ.G w1 x2 f).natDegree * fibreMax (x3Of F fc))`; `natDegree_G_le : … ≤ N - 1 + Γ.allPts.card` |
| `x4` | `bad4 F fc w1 x2 x3 u f` (… `x3`, `u`) | `atMost_bad4 : AtMost … (batchErr F fc (Γ.m + 1))` |

`batchErr_le_of_untruncated (h : F.truncatedChallenges = false) : batchErr F fc n ≤ n - 1`.
Steps `step4`, `step3` (needs `x3Of … ∉ Γ.allPts`), `step2`, `step1`; then

```lean
theorem opening_core (Γ : Grouped p) (F fc) (τ x1 x2 x3raw x4) (u) (f w)
    (hT : x3Of F fc x3raw ∉ Γ.allPts)
    (hτ : (Γ.residual (weight F fc x1) (weight F fc x4) x2 (x3Of F fc x3raw) u f w).eval τ = 0) :
    Γ.ClaimsTrue ∨ x1 ∈ Γ.bad1 F fc ∨ x2 ∈ Γ.bad2 (weight F fc x1) ∨
      x3raw ∈ Γ.bad3 F fc (weight F fc x1) x2 f ∨
      x4 ∈ Γ.bad4 F fc (weight F fc x1) x2 (x3Of F fc x3raw) u f ∨
      Γ.residual … ≠ 0                                                              -- [compiled]
theorem opening_complete (hT : x3 ∉ Γ.allPts) (hclaims : Γ.ClaimsTrue) :
    let f := ∑ i, C (x2 ^ i) * ((Γ.q w1 i - Γ.r w1 i) /ₘ vanish (Γ.pts i)); …
    Γ.residual w1 w4 x2 x3 u f w = 0                                               -- [compiled]
```

`Opening/Guard.lean`: `comValue`, `ExplainedQueries τ N queries polys` (degree, commitment,
slotwise), `Covers Γ queries polys`; `phases_spec` (the three phases compute the `Grouped`
formulas); `opening_sound` (run of `phaseA/B/C` with `dummyQueries = false`, `SrsOf τ params`,
`DualMSM.check c.dual params = true` ⟹ all query claims true ∨ `∃ Γ u, Covers ∧ (x1 ∈ bad1 ∨ x2 ∈
bad2 ∨ x3raw ∈ bad3 ∨ x4 ∈ bad4 ∨ ∃ E ≠ 0, natDegree E ≤ N ∧ E(τ) = 0)`); `opening_sound_of_guard`
(same from `GuardHolds`, for layer H). All [compiled].

## 4-5. Proof sketches (prose and Lean)

* `check_iff`: unfold `check`/`decideBool` (`Midfall.Reference.dualMSM_check_iff`,
  `rustPairingCheck_iff_spec` with `nG2Prepared = g₂⁻¹`), bilinearity, injectivity of `e(·, g₂)`
  from prime order and `P.hNonDeg`. No error term.
* `residual_dichotomy`: `commit_C_mul`, `commit_eq_iff`; case split. Error term: the root game
  (layer G), degree `≤ N`.
* `atMost_bad4`: `le_ciSup` on `batchErr` (bounded by `p`), `batchWeights_getD`. Error `batchErr (m+1)`
  (`≤ m` untruncated).
* `atMost_bad3`: `Core.atMost_roots`, `AtMost.preimage` with fibre `fibreMax`. Error
  `(N − 1 + |T|)·fibreMax` (`⌈p/2^128⌉` truncated, `1` otherwise; Core/Sampler to prove).
* `atMost_bad2`: `AtMost.biUnion` over `z ∈ T`, `Core.atMost_sum_mul_pow` (`e_i ≠ 0` because
  `z ∉ T∖S_i`). Error `|T|·(m − 1)`. (A chosen single witness would give `m − 1`.)
* `atMost_bad1`: `AtMost.biUnion` over sets and points, `le_ciSup`. Error `Σ_i |S_i|·batchErr(n_i)`.
* `step4`: evaluate `residual = 0` at `x3`, `Fin.sum_univ_castSucc`. `step3`: `Finset.prod_sdiff`
  gives `Z_T(x3) = Z_i(x3)·Z_{T∖S_i}(x3)`, multiply by `Z_T(x3) ≠ 0`. `step2`: evaluate `G = 0` at
  `z ∈ S_i`. `step1`: `Lagrange.eval_interpolate_at_node`.
* `opening_complete`: `Polynomial.dvd_iff_isRoot` on each node, `modByMonic_add_div`,
  `mul_divByMonic_eq_iff_isRoot`.
* `phases_spec`: existing `Stages/OpeningRef/Found.lean:131` (`groups_ok`), `BuildQ.lean:339`
  (`buildQ_ok`), `Proofs/Algebra/Field/Interpolation.lean:227` (`interp_eval`),
  `Stages/OpeningMsm.lean` (`finalCom_ok`, `vCalc_ok`), `msmSpecific_eq_prod` — these are stated
  at `Fr r` under generator hypotheses; restating them at general `p` is the main cost.
* No ArkLib KZG theorem is used; no hardness assumption.

## 6. Hypotheses and why

* `SrsOf τ params`: with an arbitrary `params` literal (`Kzg/Params.lean:46`) the check means nothing.
* `ExplainedQueries.deg`, `fp/wp` degrees `< N`: without a degree bound every value is explainable;
  the verifier checks no degree (R/05 §4).
* `ExplainedQueries.slotwise`, not "equal points ⟹ equal polynomials" (false in the AGM, R/05 §5.2).
* `x3 ∉ T`: supplied by `fEval` not panicking; dropped, `fEval`'s division by zero gives `0`.
* `dummyQueries = false` (SPEC S12).

## 7. Vacuity checks

`opening_complete` exhibits data where `residual = 0`, so `ClaimsTrue` is the live disjunct and the
bad sets are empty (each is conditioned on a defect). Tightness of `x2`, `x3` counts: polynomials
with the maximal number of roots exist (not written as Lean examples). `batchErr` for `≥ 3`
truncated terms: no bound known (SPEC §10.1).

## Changes with respect to SPEC §6.3

`x1`: `Σ_i |S_i|·batchErr(n_i)` (union, no choice); `x2`: `|T|·(m − 1)` instead of `m − 1` (union
over points; R/05's chosen-witness form gives `m − 1`); `x3`: fibre as the defined `fibreMax`.

## Work breakdown

| Item | Lines | Difficulty | Depends on | Risk |
|---|---|---|---|---|
| `batchWeights_getD`, `commit_eq_iff`, `check_iff` | 80 | easy | — | low |
| `residual_dichotomy` | 30 | easy | `commit_*` | low |
| four counts + `batchErr_le_of_untruncated` | 200 | easy-medium | Core/Count | low |
| `natDegree_G_le` | 60 | medium | Mathlib degree lemmas | low |
| `step1`-`step4`, `opening_core` | 250 | medium | Lagrange | medium (sums over `Fin`) |
| `opening_complete` | 150 | medium | Lagrange, division | medium |
| `phases_spec` (code lemmas 1-5 at general `p`) | 800+ | hard | existing `OpeningRef` proofs at `Fr r` | high: generalising from `Fr r` and the generator's hypotheses |
| `opening_sound`, `_of_guard` | 80 | easy | all above | low |
| Replace `Local` by Core | 30 | easy | Core/Key, Batch, Sampler | low |
