# E. The multi-point opening and the pairing step

Status: wave 2 (2026-12-27). Lean: `formal/security/MidfallSecurity/Opening/`
(`Local`, `Pairing`, `Rounds`, `Guard`, and the code lemmas in `Code/`: `Base`, `Grouping`,
`BuildQ`, `Interp`, `FEval`, `Final`, `Run`, `Labels`), all built with
`lake build MidfallSecurity.Opening.<File>`. `Local`, `Pairing`, `Rounds` and `Guard` have **no
`sorry`**. C1, C3 (§7.2) and C10 (§7.3) are applied. `phases_spec` is restated by C10 (it takes
`hlab` and concludes `DescribesRun … (Grouped.ofRun …)`) and proved in `Guard` from the five code
lemmas (§5). Of those, code lemma 1 (`grouping_sound`) is proved; code lemmas 2-5
(`buildQ_sound`, `lagrangeInterpolate_sound`, `fEval_sound`, `finalCom_sound`, `vCalc_sound`)
are stated with `sorry` bodies and are being proved separately: they are the only `sorry`s
`phases_spec` and the new headline `opening_sound_run` depend on. `hlab` is discharged for the
verifier's queries by `labelsCover_linearizeVia` (§7.3). Source: [research/05-kzg-multiopen.md](research/05-kzg-multiopen.md) (R/05).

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

`Opening/Local.lean`. Phase 1 (W1.E) is done: `commit`, `SrsOf` are Core's (`Core/Key.lean`),
`batchWeights`, `batchErr` are Core's (`Core/Batch.lean`); the local stand-ins were deleted, and
the statements of `Opening/` did not change in text (inside `namespace Midfall.Security.Opening`
the names now resolve to `Midfall.Security.*`). Kept, because Core has no counterpart:
`weight F fc c j` (`c ^ j`, cut when truncation is on), `x3Of F fc x3raw`, and
`fibreMax f := ⨆ b, Set.ncard (f ⁻¹' {b})`. `fibreMax` differs in meaning from Core's `truncMult`
(`Core/Sampler.lean`): `truncMult p numBits` is a closed-form upper bound on the fibres of
`truncate`; `fibreMax f` is the exact largest fibre of any map. **[proved]** `powers_go_eq`,
`batchWeights_getD : j < n → (batchWeights F fc c n).getD j 0 = weight F fc c j`.

`Opening/Pairing.lean`, all **[proved]**:

```lean
def GuardHolds (τ : Fr p) (g : DualMSM (Fr p) G₁ G₂ Gₜ) : Prop :=
  gsmul τ g.left.eval = g.right.eval
theorem check_iff (τ) (params) (hsrs : SrsOf τ params) (g) :
    DualMSM.check g params = true ↔ GuardHolds τ g
theorem commit_add  : commit τ (f + g) = commit τ f * commit τ g
theorem commit_C_mul : commit τ (C a * f) = gsmul a (commit τ f)
theorem commit_eq_iff : commit τ f = commit τ g ↔ f.eval τ = g.eval τ
theorem residual_dichotomy (hL : g.left.eval = commit τ Lp) (hR : g.right.eval = commit τ Rp)
    (hdegL : Lp.natDegree < N) (hdegR : Rp.natDegree ≤ N) (hg : GuardHolds τ g) :
    X * Lp - Rp = 0 ∨ (X * Lp - Rp ≠ 0 ∧ (X * Lp - Rp).eval τ = 0 ∧ (X * Lp - Rp).natDegree ≤ N)
```

Helpers: `decideBool_eq_true_iff`, `pair_g₂_eq_zero` (`e(·, g₂)` is injective on `G₁`).

`Opening/Rounds.lean`, all **[proved]**: `Grouped p` (sets `pts i`, polynomials `poly i j`,
values `val i j z`); `q`, `r` (Lagrange interpolant), `fEval`, `G`, `fin`, `v`, `residual`; bad
sets and counts:

| Challenge | Bad set (fixed before) | Count |
|---|---|---|
| `x1` | `bad1 F fc` (Γ) | `atMost_bad1 : AtMost (Γ.bad1 F fc) (∑ i, (Γ.pts i).card * batchErr F fc (Γ.n i))` |
| `x2` | `bad2 w1` (Γ, `x1`; one chosen witness `witness2 w1`) | `atMost_bad2 : AtMost (Γ.bad2 w1) (Γ.m - 1)` |
| `x3` raw | `bad3 F fc w1 x2 f` (Γ, `x1`, `x2`, `f`) | `atMost_bad3 : AtMost … ((Γ.G w1 x2 f).natDegree * fibreMax (x3Of F fc))`; `natDegree_G_le : … ≤ N - 1 + Γ.allPts.card` |
| `x4` | `bad4 F fc w1 x2 x3 u f` (… `x3`, `u`) | `atMost_bad4 : AtMost … (batchErr F fc (Γ.m + 1))` |

`batchErr_le_of_untruncated (h : F.truncatedChallenges = false) : batchErr F fc n ≤ n - 1`
(the same statement as Core's `batchErr_powers`, proved here directly, not by citing Core's,
which is still `sorry`). Steps `step4`, `step3` (needs `x3Of … ∉ Γ.allPts`), `step2`, `step1`;
then `opening_core` (true claims, or a bad challenge, or `residual ≠ 0`) and `opening_complete`
(the honest `f`, `u`, `w` give `residual = 0`). `witness2 w1 : Option 𝔽` (C1) is a point `z ∈ T`
where some set `i ∋ z` has `q_i(z) ≠ r_i(z)`, chosen by `Classical.choose`, a function of `Γ`
and `x1` only. Helpers: `pts_subset`, `witness2_spec`, `witness2_isSome`, `eval_vanish`,
`eval_vanish_ne_zero`, `eval_vanish_eq_zero`, `vanish_monic`, `natDegree_vanish`,
`eval_vanish_split`, `atMost_sum_mul_pow_pred`, `atMost_fibreMax`, `atMost_weight_cancel`,
`eval_q`, `eval_r_of_mem`, `eval_G_eq_zero`.

`Opening/Guard.lean`: `comValue`, `ExplainedQueries τ N queries polys`, `Covers Γ queries polys`;
`phases_spec` **[proved from code lemmas 2-5, which are stated in `Code/` and proved by helpers]**
(the three phases compute the `Grouped` formulas of `Grouped.ofRun`; C10 form, takes `hlab`);
`opening_sound_run` **[proved, same dependency]** (`opening_sound` at `Γ := Grouped.ofRun …`);
`runU b m` (the `u_i` the run read, `b.qEvalsOnX3.getD i 0`); `DescribesRun … Γ` (the conclusion
of `phases_spec` for a given `Γ` and `u = runU b Γ.m`); `opening_sound`,
`opening_sound_of_guard` **[proved]** through `opening_sound_core` (and `natDegree_right_le`),
from `hΓ : DescribesRun …`, not from `phases_spec` (§7.2).

## 4. Proof notes (what the proofs do)

* `check_iff`: unfold `check`, `SrsOf`; `e(L, τ·g₂) + e(R, g₂⁻¹) = e(τ·L − R, g₂)` by
  bilinearity; `pair_g₂_eq_zero`: a point `X ≠ 1` of the prime-order `G₁` generates it
  (`zpowers_eq_top_of_prime_card`), so `g₁ = k·X` and `e(g₁, g₂) = k·e(X, g₂)`, against `hNonDeg`.
* `commit_eq_iff`: `smul_left_injective` on the `ZMod p`-vector space `Additive G₁`, `g₁ ≠ 1`.
* `residual_dichotomy`: `commit_C_mul`, `commit_eq_iff`; case split; degree by `natDegree_sub_le`.
* `atMost_bad1`, `atMost_bad4`: both through `atMost_weight_cancel` (`le_ciSup` on `batchErr`,
  bounded by `Nat.card 𝔽`, and `batchWeights_getD`).
* `atMost_bad2`: case on `witness2`; `none`: `bad2` is empty; `some z`: one root set,
  `atMost_sum_mul_pow_pred` (`e(z) ≠ 0` at the `i` of `witness2_spec`, because
  `Z_{T∖S_i}(z) ≠ 0`).
* `atMost_bad3`: `atMost_roots`, `AtMost.preimage` with `atMost_fibreMax`.
* `natDegree_G_le`: `natDegree_vanish`, `Lagrange.degree_interpolate_lt`,
  `Finset.card_sdiff_add_card_eq_card`.
* `step4`: `A(x3) = Σ_{i ≤ m} c4_i δ_i` (`Fin.sum_univ_castSucc`, `linear_combination`).
  `step3`: `eval_G_eq_zero` (`Z_T(x3) = Z_i(x3)·Z_{T∖S_i}(x3)`, `field_simp`). `step2`: a bad point makes the
  witness `z'` exist (`witness2_isSome`); `G(z') = 0` with `Z_T(z') = 0`. `step1`: `Lagrange.eval_interpolate_at_node`.
* `opening_complete`: `Finset.prod_dvd_of_coprime` with `pairwise_coprime_X_sub_C` gives
  `Z_i ∣ q_i − r_i`; `modByMonic_add_div`; the residual is `(Fin − v) %ₘ (X − x3) = C 0`.
* `opening_sound_core`: unpack `DescribesRun`; `residual_dichotomy` with `Lp = wp`,
  `Rp = Fin + x3·wp − v`; `X·wp − Rp = −residual` (`ring`); `opening_core`; `Covers`; the root
  disjunct's degree from `natDegree_neg` and the dichotomy.
* No ArkLib KZG theorem is used; no hardness assumption.

## 5. `phases_spec`: how to cut it into five code lemmas

**Wave 2 (2026-12-27).** The statements below were the plan; the compiled statements are in
`Opening/Code/` and differ in small ways (for example `finalCom_sound` takes and gives `Wf`, the
sizes of an MSM; `buildQ_sound` takes `LabelsCover` for the entries and states the batched values
through `refVal`, `members` and `setOrder` of `Code/Base`; `fEval_sound` states its sum with
`interpAt`). The assembly is done and differs from the sketch at the end of this section in one
choice: `Grouped.ofArrays` indexes the sets in the order of `buildQ`'s output
(`setOrder ps`, ascending by size then number) and reads points from `ps`, not `ps'`
(`buildQ_sound` says `ps'[i] = ps[setOrder ps i]`). `Grouped.ofRun` is `ofArrays` of the result of
`constructIntermediateSets`, a function of the queries and `polys` only. `Code/Run` reads the
three phases backwards (`phaseA_inv`, `phaseB_inv`, `phaseC_inv`). `opening_sound_run` is
`opening_sound` at `Γ := Grouped.ofRun …` with `hΓ := phases_spec …`; the frozen
`opening_sound` is unchanged.

`phases_spec` says: on a run of `phaseA/B/C` without fault, there are `Γ`, `u` that cover the
queries, with degrees `< N`, `b.x3 = x3Of F fc b.x3raw`, `b.x3 ∉ Γ.allPts`, left side `commit wp`,
right side `commit (Fin + x3·wp − v)`. The existing `Stages/OpeningRef` proofs (`groups_ok`,
`buildQ_ok`, `interp_eval`, `finalCom_ok`, `vCalc_ok`) go the **completeness** way (they exhibit the
output for the generator's plan, at `Fr r`); here every lemma goes the **soundness** way: from
`= .ok …` on arbitrary input to the shape of the output, at general `p`. Notation:
`members cm s := cm.toList.filter (·.setIndex == s)` (the entries of set `s` in the order
`buildQ` pushes them); `S.idxOf z` the position of `z` in `S`.

**Code lemma 1 (grouping, `constructIntermediateSets`, `Kzg/Utils.lean:153`).** About 250 lines.

```lean
theorem grouping_sound (queries : Array (VerifierQuery (Fr p) G₁))
    (cm : Array (CD (Fr p) G₁)) (ps : Array (Array (Fr p)))
    (h : constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) queries = .ok (cm, ps)) :
    (∀ S ∈ ps, S.toList.Nodup) ∧
    (∀ c ∈ cm, c.setIndex < ps.size ∧ c.evals.size = (ps.getD c.setIndex #[]).size ∧
      ∃ k : Fin queries.size, c.commitment = queries[k].commitment) ∧
    (∀ k : Fin queries.size, ∃ c ∈ cm, ∃ ℓ,
      kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) queries[k].commitment c.commitment = true ∧
      (ps.getD c.setIndex #[])[ℓ]? = some queries[k].point ∧ c.evals[ℓ]? = some queries[k].eval)
```

(The `DuplicatedQuery` check, by point *value*, is what makes the third conjunct hold for two
queries on one commitment at equal points: R/10 P4, MO1.)

**Code lemma 2 (`buildQ`, `MultiOpen.lean:145`).** About 200 lines. Needs a hypothesis that
`phases_spec` does not have (§7.3): a `Linear` commitment carries at least as many labels as
points, because `buildQ` zips terms with labels (`:165`) and drops the extra terms.

```lean
def LabelsCover : CommitmentReference (Fr p) G₁ → Prop
  | .linear pts _ labels => pts.size ≤ labels.size
  | _ => True

theorem buildQ_sound (F : Features) (fc : FieldConsts (Fr p)) (x1 : Fr p)
    (cm : Array (CD (Fr p) G₁)) (ps : Array (Array (Fr p)))
    (qc : Array (MSMKZG (Fr p) G₁)) (qe ps' : Array (Array (Fr p)))
    (h : MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F fc x1 cm ps = .ok (qc, qe, ps'))
    (hcm : ∀ c ∈ cm, c.setIndex < ps.size ∧ c.evals.size = (ps.getD c.setIndex #[]).size)
    (hlab : ∀ c ∈ cm, LabelsCover c.commitment) :
    ∃ σ : Fin ps.size ≃ Fin ps.size,
      qc.size = ps.size ∧ qe.size = ps.size ∧ ps'.size = ps.size ∧
      ∀ i : Fin ps.size,
        ps'.getD i #[] = ps.getD (σ i) #[] ∧
        (qc.getD i MSMKZG.init).eval =
          ((members cm (σ i)).mapIdx fun j c => gsmul (weight F fc x1 j) (comValue c.commitment)).prod ∧
        ∀ ℓ < (ps.getD (σ i) #[]).size, (qe.getD i #[]).getD ℓ 0 =
          ((members cm (σ i)).mapIdx fun j c => weight F fc x1 j * c.evals.getD ℓ 0).sum
```

(`σ` is the sort by set size, `:409-424`; it depends on the sizes only, not on `x1`.
`msmSpecific_eq_prod`, `AccumulatorVerdict.lean:851`, is already at general `p`.)

**Code lemma 3 (interpolation, `Arith.lean:283`, `:176`).** About 150 lines.

```lean
theorem lagrangeInterpolate_sound (points evals coeffs : Array (Fr p))
    (hnd : points.toList.Nodup) (hsz : evals.size = points.size)
    (h : lagrangeInterpolate points evals = .ok coeffs) (x : Fr p) :
    evalPolynomial numThreads coeffs x =
      .ok ((Lagrange.interpolate points.toList.toFinset id
              (fun z => evals.getD (points.idxOf z) 0)).eval x)
```

(`Proofs/Algebra/Field/Interpolation.lean:227`, `interp_eval`, is the same fact at `Fr r`.)

**Code lemma 4 (`fEval`, `MultiOpen.lean:205`).** About 120 lines, on top of lemma 3.

```lean
theorem fEval_sound (ps qe : Array (Array (Fr p))) (us : List (Fr p)) (x2 x3 fe : Fr p)
    (hsz : qe.size = ps.size) (hus : us.length = ps.size) (hnd : ∀ S ∈ ps, S.toList.Nodup)
    (hqe : ∀ i, (qe.getD i #[]).size = (ps.getD i #[]).size)
    (h : MultiPrepare.fEval ps qe us x2 x3 = .ok fe) :
    (∀ S ∈ ps, x3 ∉ S) ∧
    fe = ∑ i : Fin ps.size, x2 ^ (i : ℕ) *
      (us.getD i 0 - (Lagrange.interpolate (ps.getD i #[]).toList.toFinset id
          (fun z => (qe.getD i #[]).getD ((ps.getD i #[]).idxOf z) 0)).eval x3) /
      (Grouped.vanish (ps.getD i #[]).toList.toFinset).eval x3
```

(Horner over the reversed list is `Σ_i x2^i t_i`; `invert den = none` exactly when some factor
`x3 − z` is zero.)

**Code lemma 5 (`finalCom`, `vCalc`, `MultiOpen.lean:231`, `:246`).** About 100 lines.

```lean
theorem finalCom_sound (F : Features) (fc : FieldConsts (Fr p)) (qc : Array (MSMKZG (Fr p) G₁))
    (fCom : G₁) (x4 : Fr p) (fcm : MSMKZG (Fr p) G₁)
    (h : MultiPrepare.finalCom F fc qc fCom x4 = .ok fcm) :
    fcm.eval = (qc.toList.mapIdx fun i m => gsmul (weight F fc x4 i) m.eval).prod *
      gsmul (weight F fc x4 qc.size) fCom
theorem vCalc_sound (F : Features) (fc : FieldConsts (Fr p)) (us : List (Fr p)) (fe x4 v : Fr p)
    (h : MultiPrepare.vCalc F fc us fe x4 = .ok v) :
    v = (us.mapIdx fun i u => weight F fc x4 i * u).sum + weight F fc x4 us.length * fe
```

(The two power streams of the code, R/05 §3.5 item 5, both become `weight F fc x4 i`.
`MSMKZG.collapse` must be shown to keep `eval`.)

**Assembly** (about 150 lines): unfold the three `run`s (`TranscriptM` binds) to name `cm`, `ps`,
`qc`, `qe`, `ps'`; set `Γ.m := ps'.size`, `Γ.pts i := (ps'.getD i #[]).toList.toFinset`,
`Γ.n i := (members cm (σ i)).length`, `Γ.poly i j := polys k₀` with `k₀` the query of lemma 1
whose commitment is that entry's, `Γ.val i j z := entry.evals.getD ((ps'.getD i #[]).idxOf z) 0`,
`u i := b.qEvalsOnX3.getD i 0`. `Covers` from lemma 1 and `ExplainedQueries.slotwise`; degrees
from `ExplainedQueries.deg`; `b.x3 = x3Of …` by the code of `phaseB`; `x3 ∉ T` from lemma 4; the
left side is `π` (`hw`); the right side by lemmas 2, 5, `commit_add`, `commit_C_mul`,
`ExplainedQueries.eq`, `hf`, and `v = Γ.v …` by lemmas 3-5. Total about 950 lines.

## 6. Hypotheses and why

* `SrsOf τ params`: with an arbitrary `params` literal (`Kzg/Params.lean:46`) the check means nothing.
* `ExplainedQueries.deg`, `fp/wp` degrees `< N`: without a degree bound every value is explainable;
  the verifier checks no degree (R/05 §4).
* `ExplainedQueries.slotwise`, not "equal points ⟹ equal polynomials" (false in the AGM, R/05 §5.2).
* `x3 ∉ T`: supplied by `fEval` not panicking; dropped, `fEval`'s division by zero gives `0`.
* `dummyQueries = false` (SPEC S12).
* `hΓ : DescribesRun …` in `opening_sound`, `opening_sound_of_guard`: where the run enters
  (`Covers`, degrees, `x3 = x3Of …`, `x3 ∉ T`, the two sides of the pairing input). `hN` was
  dropped with C3 (it was needed only by the vacuous form).
* Unused: `hτ` in `opening_core` (the conclusion's last disjunct is `A ≠ 0` alone).

## 7. Vacuity checks, and a finding

### 7.1 What is not vacuous

`opening_complete` exhibits data where `residual = 0`, so in `opening_core` `ClaimsTrue` is the
live disjunct and the bad sets are empty (each is conditioned on a defect). The bad sets of
`Rounds` take `Γ`, `u`, `f` as parameters, so each count is for data fixed before its challenge.

### 7.2 Finding: `opening_sound` and `opening_sound_of_guard` were vacuous; C3 applied

The wave-1 form had the right disjunct `∃ Γ u, Covers Γ queries polys ∧ (x1 ∈ Γ.bad1 ∨ … ∨
∃ E ≠ 0, E.natDegree ≤ N ∧ E.eval τ = 0)`. With `hN : 1 ≤ N` it always held: take for `Γ` one
singleton set per query (it covers them) and `E = X − C τ`. Checked in Lean on 2026-12-27 (a
scratch file outside the package, not kept): that conclusion was proved for arbitrary inputs and
`N ≥ 1`, with no hypothesis on the run. Two reasons: (a) `E` was existential, so any root of any
polynomial counted; (b) `Γ`, `u` were existential, so they could be chosen after the
challenges. Found by: proving `opening_sound_core`, then asking whether its conclusion needs
`phases_spec` at all.

**Applied form (C3, wave 1b).** `Γ` is a parameter with the hypothesis
`hΓ : DescribesRun fc F queries a b c τ N polys fp wp Γ`; `u` is `runU b Γ.m`, the values the
run read; the root disjunct is the run's residual
`A = Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m) fp wp`
with `A ≠ 0 ∧ A.natDegree ≤ N ∧ A.eval τ = 0`. `A` is built from `Γ.poly` (the explaining
polynomials), `fp`, `wp`, the challenges and `u`, never from `τ`: instantiated with the
`Reps.poly` of the algebraic representations (data fixed before `τ` is used), it is the
polynomial of layer G's root game (SPEC V13). The theorem holds for every `Γ` that describes the
run, so layer F instantiates it with the grouping the run builds, which is a function of the
queries and `polys` only and so is fixed before `x1`; then each bad set is fixed before its
challenge. Not done: that grouping as a definition (`Grouped.ofRun`, the assembly of §5), and a
`phases_spec` concluding `DescribesRun` for it (C10, §7.3); `phases_spec` keeps its statement and
is not used by `opening_sound`, since `∃ Γ u` cannot name the run's grouping. The headline T3
(`Statements.lean`) is not affected.

### 7.3 Proposal C10: the hypothesis a strengthened `phases_spec` needs

`buildQ` builds the MSM of a commitment by zipping its terms with its labels
(`MultiOpen.lean:160-166`); a `Linear` commitment with fewer labels than points loses its last
terms, so `qComs[i]` is then not `Σ_j c1_j · comValue`. Today's `phases_spec` may still be
true because its `Γ` is existential (extra claims of a chosen `Γ` can absorb the difference; not
checked in Lean), but the strengthened form, `DescribesRun … (Grouped.ofRun …)`, is false for
such queries. **Proposed (owner's approval needed; `phases_spec`'s statement is not changed
here):** add to the strengthened `phases_spec` the hypothesis
`hlab : ∀ k : Fin queries.size, LabelsCover queries[k].commitment`, with

```lean
def LabelsCover : CommitmentReference (Fr p) G₁ → Prop
  | .linear pts _ labels => pts.size ≤ labels.size
  | _ => True
```

to be discharged by layer A/F for the queries the verifier builds. Found by: writing the
statement of code lemma 2 (`buildQ_sound`, §5) against the code of `buildQ`.

**Accepted (SECURITY-PLAN S20) and applied in wave 2**: `phases_spec` and `opening_sound_run`
take `hlab`. **How the assembly discharges it** (`Opening/Code/Labels.lean`, no `sorry`):
`labelsCover_linearizeVia` proves `∀ k, LabelsCover qs[k].commitment` for every `qs` with
`linearizeVia chunkPartials delta vk tr.adviceCommitments committed y beta gamma theta trash chal
alg = .ok qs`, under the hypotheses of the main package's `linearizeVia_queries`: `TraceShape vk
tr`, `AlgebraShape vk (committedColumns F) alg` and `committed.size = 1`. The proof: the queries
are slot queries (one-piece, `collectQueries_shape`) followed by the linearization query, which
`VerifierQuery.newLinear` builds and which checks `points.size == baseLabels.size`
(`query.rs:222`). These `qs` are exactly the queries of the opening:
`ZeroSafe.prepareFromAlgebraVia` passes the result of `linearizeVia` to
`pcs.multiPrepare`, and `multiPrepare` is `phaseA` (with the `Pcs.kzg … false` flag, no dummy
queries), `phaseB`, `phaseC`. Where the hypotheses come from, as in the main package's
`reads_secondHalfVia` (`Schedule/Opening.lean`): `TraceShape` and `AlgebraShape` are the
postcondition of `reads_firstHalf` (`Schedule/Walk.lean`, from the parse, for any key, `KeyOf`
not needed), and `committed.size = 1` is `split <;> rfl` on the Solidity shape
(`solCommitted`, `solInstances inst`). What is left to the assembly: naming the run's `qs` and
the three phase runs inside `prepareFromAlgebraVia` (unfold the `StateT` binds, as `Code/Run`
does for the phases).

### 7.4 Cross-check with the paper

Boneh, Drake, Fisch, Gabizon, ePrint 2020/081, §4 (the variant with two group elements, which
halo2 follows) argues knowledge soundness in the AGM round by round: the combining challenge
(our `x2`) is bad with probability about `k/|F|` (their Claim 3.2, `k` the number of sets), the
evaluation point (our `x3`) about `2d/|F|`. Halo2 adds `x1` (batching inside a set) and `x4`
(folding `f` and the `q_i` into one opening at `x3`) and sends `u_i = q_i(x3)`. Our `x3` count
(`(N − 1 + |T|)·fibreMax`) matches the paper's order. Our `x2` count is `m − 1`, within the
paper's `k` (C1: `bad2` is on one chosen witness, as in Claim 3.2; the
wave-1 union over points gave `|T|·(m − 1)`).
`batchErr` for `≥ 3` truncated terms: no bound known (SPEC §10.1, R/10 §6.5).

## Changes with respect to SPEC §6.3

`x1`: `Σ_i |S_i|·batchErr(n_i)` (union, no choice); `x2`: `m − 1`, as in SPEC (C1, one chosen
witness); `x3`: fibre as the defined `fibreMax`.

## Work breakdown

| Item | Lines | Difficulty | Depends on | Risk | Status |
|---|---|---|---|---|---|
| Replace `Local` by Core | 30 | easy | Core/Key, Batch, Sampler | low | **done** (2026-12-27); `weight`, `x3Of`, `fibreMax` kept |
| `batchWeights_getD`, `commit_eq_iff`, `check_iff` | 80 | easy | — | low | **done** |
| `residual_dichotomy` | 30 | easy | `commit_*` | low | **done** |
| four counts + `batchErr_le_of_untruncated` | 200 | easy-medium | Core/Count | low | **done** |
| `natDegree_G_le` | 60 | medium | Mathlib degree lemmas | low | **done** |
| `step1`-`step4`, `opening_core` | 250 | medium | Lagrange | medium | **done** |
| `opening_complete` | 150 | medium | Lagrange, division | medium | **done** |
| `opening_sound`, `_of_guard` | 80 | easy | all above | low | **done** (C3 form, from `DescribesRun`, §7.2) |
| `phases_spec`: code lemma 1 `grouping_sound` | 110 | hard | `Kzg/Utils`, main `Grouping` | high | **done** (wave 2, `Code/Grouping`, through `grouping_ok`) |
| `phases_spec`: code lemma 2 `buildQ_sound` | 200 | hard | lemma 1, `msmSpecific_eq_prod` | high (needs `LabelsCover`, §7.3) | stated (`Code/BuildQ`), proof given to a helper |
| `phases_spec`: code lemma 3 `lagrangeInterpolate_sound` | 150 | medium | `interp_eval` at `Fr r` | medium | stated (`Code/Interp`), proof given to a helper |
| `phases_spec`: code lemma 4 `fEval_sound` | 120 | medium | lemma 3 | medium | stated (`Code/FEval`), proof given to a helper |
| `phases_spec`: code lemma 5 `finalCom_sound`, `vCalc_sound` | 100 | medium | `collapse` keeps `eval` | low | stated (`Code/Final`), proof given to a helper |
| `phases_spec`: phase inversions, MSM lemmas | 340 | medium | — | low | **done** (`Code/Run`, `Code/Base`) |
| `phases_spec`: assembly, `Grouped.ofRun` | 330 | medium | lemmas 1-5 | medium | **done** (`Guard`; C10 form) |
| `opening_sound_run` | 30 | easy | `phases_spec` | low | **done** (`Guard`) |
| `hlab` for the verifier's queries | 70 | easy | main `Schedule/Queries` | low | **done** (`Code/Labels`, `labelsCover_linearizeVia`, §7.3) |
