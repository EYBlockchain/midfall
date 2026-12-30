# Delegation log

One line per task accepted or blocked under [DELEGATION.md](DELEGATION.md).

| Date | Task | Files | `sorry` before → after | Commit | Summary | Suspicious |
|---|---|---|---|---|---|---|
| 2026-12-24 | baseline | — | 122 | — | crude skeleton, whole package builds, freeze baseline recorded | — |

## 2026-12-27, wave 1: layers E, A, D merged (main session)

| Layer | Open proofs removed | Left in the layer | Findings |
|---|---|---|---|
| E (opening) | 18 | `phases_spec`, cut into five code lemmas in chapter E §5 | `opening_sound`, `opening_sound_of_guard` vacuous as stated (C3); `phases_spec` needs a "labels cover points" hypothesis; the same trap in `Layers.errPoly` (C2); `x2` count looser than the papers (C1) |
| A (refinement) | 3 (plus `Abstract/Formulas.lean`, drafted, checked by `#eval` on 8 toy runs, not wired in) | `verify_congr_of_queries`, `challenge_eq`, `verify_refines_abs` | layer A's `KeyShape` lacks `TraceKey.rows`: where `n = 0` the run's `x^(n−1)·x` and `Abs.Accepts`'s `x^n` differ; switching T1 to Core's `KeyShape` removes it. The freeze script ended a theorem at the `:=` of a `let` in its statement (fixed) |
| D (LogUp) | 17 | none in the layer; the row reading of `lookupPolys` is outside it | `rowIdentities_exists` does not use `hu`, `hchar` |

Whole package after the merge: `lake build` succeeds, 84 declarations use `sorry` (was 122), freeze
baseline 795 items. Phase-1 renames accepted under S16 (statement-changes.md R1).

## 2026-12-27, wave 1: Core and H merged (main session)

| Layer | Open proofs removed | Left in the layer | Findings |
|---|---|---|---|
| Core | 4, plus `Core/Examples.lean` (key conditions hold on a 1-row and a 4-row circuit; `batchErr` attained at `p = 5`) | `card_truncate_fibre_le` (false, C4) and the lemmas other layers did not need yet | `card_truncate_fibre_le` false for `numBits > 512` (C4) |
| H (accumulator) | 21 | `eval_fromDualMsm` | `Statements.DeferredCheckSound` (T5) false as stated (C5); `Accumulator.deferredCheckSound`, the corrected form, has no `sorry` in its closure |

Whole package after the merge: `lake build` succeeds, 59 declarations use `sorry` (was 122).
Phase-1 removals in H accepted under S16 (R1).

## 2026-12-27, wave 1: B merged; panic survey (main session)

| Layer | Open proofs removed | Left in the layer | Findings |
|---|---|---|---|
| B (gates, trash, quotient) | 22 | `exists_trash_poly` (false for `n = 0`, C6) | C6 |
| T10 survey (read only) | — | — | `NoPanic` false: a proof with a lookup evaluation `−β` makes the Rust verifier panic (SPEC §10.7a); also `2^31` inputs, and `x3` on an opening point; C7 |

Whole package after the merge: `lake build` succeeds, 37 declarations use `sorry` (was 122).

## 2026-12-27, wave 1: C merged (main session)

| Layer | Open proofs removed | Left in the layer | Findings |
|---|---|---|---|
| C (permutation) | 14 (`perm_sound_polys` now has no `sorry` in its closure) | `expressions_eq_eval` (false for `b ≥ n`, C8) | C8 |

Whole package after the merge: `lake build` succeeds, 23 declarations use `sorry` (was 122).

## 2026-12-27, wave 1: I merged; wave 1 closed (main session)

| Layer | Open proofs removed | Left in the layer | Findings |
|---|---|---|---|
| I (non-vacuity) | 2, plus 8 kernel-checked accept/reject verdicts on literal messages (permutation, lookup, trash, the joint key, the forgery, the SRS falsifier) and `gate_jointWitness` (T8 at `p = 7681`) | the 9 links "fixture output = literal" in `FullLit.lean`, checked by `#guard` only | T8 is met by the gate-only circuit (C9) |

Building: `Witness/Stated.lean` imports the six kernel-check modules, which peak at 6 to 14.5 GB
each. Built one at a time on an idle machine they take 9 to 86 s each, 5.5 min in all; in
parallel under load they took up to 21 min and could exceed 32 GiB together. Build them one at a
time (`lake build MidfallSecurity.Witness.<M>`) before the root.

**Wave 1 in numbers.** 122 → 20 declarations of the package use `sorry` (the 21st warning is
ArkLib's own). What is left: A `verify_congr_of_queries`, `challenge_eq`, `verify_refines_abs`;
E `phases_spec`; H `eval_fromDualMsm`; G the three game lemmas (not in wave 1); I the 9 links;
and three statements found false (C4, C6, C8). The headline theorems themselves are not yet
assembled: `Statements.lean` states them as propositions, and only T5 (in its corrected form,
`Accumulator.deferredCheckSound`) and T8 (`gate_jointWitness`) have proofs. Nine statement
proposals C1 to C9 wait for the owner.

## 2026-12-27, wave 1b: Core (C4) and B (C6) merged (main session)

Core has no `sorry` left; `Piop/Vanishing/` has none either. Layer B's list of what the assembly
(O3.1) still needs from it: a `PolyEnv` built from `KeyOf` and `extract` with `Interpolates`
(advice columns past `numAdviceColumns` get the polynomial 0); a proof that the verifier's flat
list of identities at `x` (`Verifier.lean:386`) is the layer's list (gates: `readFixedEvals`
gives `EvalsTrue (env.eraseSimple cs)`, a gate's tag is its `firstSimple`); the degree bound
`hΔ` for `atMost_badX` (`natDegree_combine_le`, degree bounds of the gate and trash identities);
a layer-B lemma for `lagrangeTriple`, which C's `Bridge.lean` expects. Already holding:
`selectorsLinear_of_core`, `DomainOk.primitive`, `VanishesOnDomain = ZeroOnRows`, D's `P` as
`denotePoly env`.

## 2026-12-27 afternoon: wave 2 merges, plan review, stop

Merged into the main worktree: layer B wave 2 (B1–B4, glue to C, D, E); layer F wave 2
(`Layers.ofLayers` 4 of 16 fields, 11 links); T2 agent (`Completeness/`, the corrected T2 up to
four stages; C16); layer I (T8 proved, `Witness/FullCore.lean`); T11/T12 agent (`Code/Canonical`,
`Code/InputsBound`; C17); layer G (`ks_count`, `card_badHit_le`, `card_coll_le`) with its helper
(`Game/TableCount`, `Game/Bytes`); falsifiers (`Falsifiers/`, chapter V3); layer E (`phases_spec`
in the C10 form from the code lemmas, `Grouping`, `Labels`, `Run`) with its two helpers
(`Interp`, `FEval`, `Final`, `BuildQ`). The plan review (Fable) wrote SECURITY-PLAN §7a and
DELEGATION Phase 7; its proposals are C12's text and C18–C23 (S26).

Stopped by the owner's request before they reported: layers A, E (after its hand-off), F (wave
2b), Core (C15), B (W7.S5), H, T9, T10, T11/T12 (W7.G2a), I (W7.I1), the four refinement helpers
and W7.S4. Each worktree's changes are saved in `security-prototypes/_handoff/stopped/` (ignored
by git): `<name>.own.patch` is the agent's own work over the base it applied, `<name>.full.patch`
everything over its commit. Not merged; the worktrees are kept.

## 2026-12-29, Step 0 salvage and Step 1 statement changes (DeepSeek V4.1 Flash)

- T9.own salvaged: `Code/KeyCheck.lean`, `KeyCheckExamples.lean`, `docs/security/K-keycheck.md`; built; axioms propext/Classical.choice/Quot.sound; commit 2d8f93a9.
- H.own salvaged: `Accumulator/Fold.lean` (`eval_fromDualMsm` now proved), `Accumulator/Ivc.lean`, `Assembly/T6.lean` (draft, kept unimported); commit 35739728.
- T10.own salvaged: `Code/{Safe,Trace,Queries,FirstHalf,NoPanic,Refute}.lean`, `docs/security/J-code.md`; fixed a `set_option`/docstring syntax error in `NoPanic.lean`; commit 996146e4. Proposal C24 written from P7 with `not_noPanic` as counterexample.
- A.own and the four refinement helpers salvaged (S18; `WalkScratch.lean` dropped); 9 residual `sorry` in `Abstract/` (Chain 2, RowIdentities 1, RowNamed 1, RowOpening 4, RowPairing 1) plus 2 new `sorry` in `Refinement.lean` for the C12 rows; commit records S18.
- E.own was already merged (no diff). Core.own salvaged (C15, `extract` by schedule; `Gates.lean` has one `sorry`).
- F.own salvaged (C13, C14, C16); I.own and T1112.own already merged (no diff).
- Step 1 statement changes applied: C12 definitions in `Abstract/Formulas.lean` (and `Abs.Proof` moved there), C17 (T12), C18 (`inst.size < 2^31`), C19 (`badSet`, `roundDegree`, `BadSetsSmall`), C20 (concrete T6), C21 (remove `Statements.All`); baseline recorded with `freeze.py record`.
- W7.G2a: `Assembly/Game.lean` added; `refProtocol`, `init_size`, `init_prefix`, schedule-shaped `block_inj`, `digest_fibre_bound` proved; unconditional `block_inj` refuted (`not_block_inj_off_schedule`, `encode_one_eq_four_zeros`), proposal C25 written; commit 4c11b030.
- W7.T2 stages: `honestMsgs_schedule` (S0) and `firstHalf_ok` (S2) proved in `Completeness/Stages.lean`; S4a `opening_run` and S3 `linearize_ok` found false (raw vs sorted point sets, weak `QueriesHonest`, missing fixed-query/phase bounds in `KeyOf`); proposal C26 written; `opening_stage_corrected` stated.

## 2026-12-29, layer-A T1 completion (DeepSeek V4.1 Flash)

- W7.A6/A7 (C12): `Abstract/RowLinearize.lean` now proves `rowLin_claimsOf_eq` (own `Formulas.claimsOf`
  equals `Abs.claimsOf` on collected queries), `rowLin_refVal_of_slot`, the collect-values block
  lemmas (`rowLin_perm_values`, `rowLin_lookup_values`, `rowLin_sigma_values`,
  `rowLin_collect_values`), and prefix variants of the slot-commitment helpers; commits 47284db0.
- `Abstract/RunChain.lean`: `run_reads` proved via `run_reads_strong`; `challenge_eq_open` proved by
  connecting `openT_run_of_slots`, `OpenSteps`, and phases A/B/C; commit 4f9996f8.
- `Abstract/Refinement.lean`: `verify_refines_abs` fully proved, no `sorry`; `#print axioms` gives
  exactly `[propext, Classical.choice, Quot.sound]`.
- Remaining root `sorry`: `Abstract/Chain.lean:verify_congr_of_queries` and the two false/blocked
  `Completeness/Stages.lean` stages (C26). Unimported modules still have
  `Assembly/Identities.lean:identities_values` and the two false `Code/NoPanic.lean` stages (C24).

## 2026-12-29, W7.S5 identities completion and C27 (DeepSeek V4.1 Flash)

- `Assembly/Identities.lean` builds standalone again (earlier `linEvalOf_eq_finset` /
  `fixedBatch_eq_finset` length repairs committed in 6a4a997d).
- Added and proved the family bridges from `Formulas.identitiesOf` to `identityEntries`:
  `gateValues_eq_gateEntries_keyOf`, `columnEval_eq_of_evalsTrue`, `lagrangeOf_eq_lag_basis`,
  `permValues_eq_permIdentitiesC` (plus `permValues_columns_ok`), `lookupValues_eq_lookupPolys`
  and `lookupValues_eq_lookupIdentitiesC`, `trashValues_eq_trashIdentity` and
  `trashValues_eq_trashIdentitiesC`, and the schedule length facts (`parse_evals_length`,
  `splitEvals_trash_length`, `splitEvals_lookups_length`).
- Proved `identities_values_of_delta` and `identities_abs_of_delta` (the frozen statements plus
  `hD : DeltaOf E C`), commit a1e9b6dc. The frozen `identities_values` / `identities_abs` lack
  `DeltaOf E C`; proposal C27 written. `identities_values` remains the only `sorry` in the file.
- Verified `lake build MidfallSecurity.Assembly.Identities` succeeds (only that `sorry` warning)
  and `python3 formal/security/tools/freeze.py check` says OK.

## 2026-12-29, layer G chain congruence and partial headline file (DeepSeek V4.1 Flash)

- `verify_congr_of_queries` proved in `Abstract/Chain.lean` (with helpers: readAlgebra success
  no-public-or-`hni`, sponge transport on success, phase A/B/C outcome congruence, multiPrepare
  and prepare congruence); no `sorry` in the file; `#print axioms verify_congr_of_queries` gives
  `[propext, Classical.choice, Quot.sound]`; commit f793dca1.
- Added `Assembly/Headline.lean` and `Checks.lean` with the headline theorems currently closed
  without an owner decision: T5, T6, T8 (joint witness and known-secret forgery), T9 first half
  and a kernel-checked wide example for the second half, T11, T12, `BadSetsSmall`; each
  `#print axioms` is `[propext, Classical.choice, Quot.sound]`.
- Still open: T1 converse (W7.A8), T2 (false as frozen, C26), T3/T7 assembly (W7.S6, uses the
  C27-corrected identities lemmas), T4 (C25), T10 (false as frozen, C24), and the frozen
  `identities_values` / `identities_abs` C27 statements.

## 2026-12-29, W7.S6 assembly adapters (DeepSeek V4.1 Flash)

- `Assembly/AbsSound.lean` added (unimported by the root): `badChallenge_of_mem_badSet`
  and the three `outcome_of_*` introductions, plus the S7 row adapters
  `chunk_selector`, `chunk_table`, `chunk_inputTuples`, `core_lookup_of_lookupSatisfied`,
  `core_copies_of_perm`, `core_trash_of_trashHoldsOn`, `core_lookup_of_chunks`,
  `core_satisfied_of_layers`, `satisfied_of_layer_sound` (packages
  `vanishing_layer_sound`, `perm_sound_of_vanishes`, `lookup_sound_of_vanishes` into
  `Circuit.Satisfied` once the named challenges are outside their unguarded bad sets), and
  `satisfied_of_abs` (wires `identities_abs_of_delta` plus `FormsEnv` into those layers).
- `lake build MidfallSecurity.Assembly.AbsSound` succeeds (the imported frozen
  `Assembly/Identities.lean:identities_values` still reports its C27 `sorry` warning).
- Next W7.S6 pieces: remaining S1 zero-safe refinement, S8 guarded bad-set/errPoly wiring on a
  concrete `Pending`, and the opening-claims -> `FormsEnv` step.

## 2026-12-29, W7.S6 zero-safe refinement (S1) (DeepSeek V4.1 Flash)

- Added zero-safe lookup/identity bridges in `Abstract/RowIdentitiesAux.lean`
  (`lkStepZS`, `lookupExpressionsVia_eval_ok`, `lookupExpressionsVia_zeroSafe_trim`,
  `lookup_ok_zeroSafe`, `lookups_ok_zeroSafe`) and `Abstract/RowIdentitiesZeroSafe.lean`
  (`pei_run_zeroSafe`, `identities_eq_zeroSafe`).
- Generalized `Abstract/RowLinearize.lean` and `Abstract/Chain.lean`/`RunChain.lean`
  (`phaseA_qEvalSets_size`, `challenge_eq_open`) to arbitrary `ChunkPartials p`, so the row
  lemmas cover zero-safe linearization; updated `Abstract/Refinement.lean` calls to pass
  `rustPartials`.
- Added `Abstract/RefinementZeroSafe.lean` with `verifyVia_zeroSafe_refines_abs`: on scheduled
  messages `ms` (explicit schedule hypothesis), an accepted zero-safe wire proof gives
  `Abs.AcceptsZS` on `Abs.parse vk F ms`.
- Standalone builds of all new/modified modules succeed; root `lake build` succeeds and
  `freeze.py check` is OK. Next: connect S1 to T3 (the frozen T3 statement has no schedule
  hypothesis on `ms`; this needs checking/proposing) and guarded bad-set/errPoly pending wiring.

- Added `verifyVia_zeroSafe_refines_abs_readMsgs` (the T7-facing form of S1) and proposal C28:
  `SoundCore`/`SoundCoreReference`/`ContractSoundCore` need the schedule conjunct on `ms`;
  `contractSoundCore_of_soundCore` already has it from `readMsgsVia_scheduled` and discards it.

## 2026-12-29, W7.S6 concrete Pending and bad-set branch wiring (DeepSeek V4.1 Flash)

- Added in `Assembly/AbsSound.lean`: `pointPolyOf`, `openingErrPoly` (the opening residual for
  `Layers.errPoly`), `soundPending` (concrete `badSet`, `roundDegree`, `errPoly`; game fields
  inherited from a base `Pending` so T4 is not made vacuous), the simp lemmas for its fields,
  `badChallenge_of_mem_badSet_sound`, and the named-round branch equalities
  `badSet_{theta,beta,gamma,y,x}_eq` plus membership bridges `mem_badSet_{x1,x2,x3,x4}_iff`.
- Still open in W7.S6: the guard bounds (`openingGuard1`, degree/all-points/x3 guards) and the
  `Grouped.ofAbs` / `openingGrouped` equality; then the opening `ClaimsTrue -> FormsEnv` adapter.

- Proved the opening grouping equality in `Assembly/AbsSound.lean`: `claimPoly`,
  `heq_fun_fin_congr`, `groupedOfSets_eq_ofAbs`, `openingGrouped_eq_groupedOfSets`,
  `linComOf_eq_absLinComOf`, `linEvalOf_toList`, and
  `groupedOfAbs_eq_openingGrouped` (turning an `Abs.AcceptsZS` value into `openingGrouped`).

- Proved `queryShape_length_le_qBound` in `Assembly/AbsSound.lean`, with helpers
  `divCeil_le_self`, `length_le_flatten_of_nonempty`, `helperCount_le_input`,
  `permSets_le_columns`, `permShape_length_le`, `lookupPart_length_le`, `sum_map_const_nat`.
  This bounds the number of opening claims by `qBound C`, the input to the opening guard bounds.

## 2026-12-29, W7.S6 opening guards, prefix congruence and roundtrip (DeepSeek V4.1 Flash)

- `Opening/Abs.lean`: `setsOf_card_bounds` (number of sets, points and members per set bounded by
  the number of claims; points belong to the claim list).
- `Assembly/AbsSound.lean`: `groupedOfSets_allPts_card_le`,
  `emptyGrouped_openingGuard1`, `groupedOfSets_openingGuard1`,
  `openingGuard1_openingGrouped`, `openingGrouped_m_le_qBound`,
  `openingGrouped_allPts_card_le`.
- `Assembly/OpeningDeg.lean` (from the parallel degree-bound subagent, commit cherry-picked):
  `linPolyOf_natDegree_lt`, `polyAtSlot_natDegree_lt`, `queryPoly_natDegree_lt`,
  `groupedOfSets_poly_natDegree_lt`, `repsPoly_natDegree_lt`, `openingGrouped_x3Guard`.
- `Assembly/X3Idem.lean`: `truncate_truncate`, `x3Of_x3Of`, `mem_bad3_x3Of`.
- `Assembly/OpeningCongr.lean`: `openingGrouped_congr` (depends only on challenge fields up to
  `x`), `openingGrouped_take_eq`, and `x1Bad_take_eq`/`x2Bad_take_eq`/`x3Bad_take_eq`/
  `x4Bad_take_eq` (opening bad sets are unchanged by truncating the challenge prefix at the
  round).
- `Assembly/OpeningMsCongr.lean`: `openingGrouped_congr_ms`, `openingGrouped_take_ms_eq`
  (opening grouping unchanged by truncating messages after `commitReads ++ evalReads`).
- `Assembly/ChallengesRoundtrip.lean`: `abs_challenges_eq_chOfPrefix`,
  `chOfPrefix_challengeList_of_abs` (reconstructing the abstract challenges from
  `challengeList`).
- All listed public theorems build with only `[propext, Classical.choice, Quot.sound]`.

- `Assembly/OpeningOutcome.lean` (from the parallel opening-outcome subagent, commit f77c521f):
  `outcome_of_opening` wires the five branches of `opening_abs` into `Outcome` for
  `Layers.ofLayers (soundPending base)` (opening bad-set prefixes and `x3` cut via
  `mem_bad3_x3Of`; residual matched to `openingErrPoly`; `pointPolyOf_eq_msgPoly`,
  `eval_eq_of_commit_eq_pointPolyOf`).
- `Assembly/LayerOutcome.lean`: `badChallenge_of_mem_thetaBad`, `badChallenge_of_mem_betaBad`,
  `badChallenge_of_mem_gammaBad`, `badChallenge_of_mem_badTrashAll`,
  `badChallenge_of_mem_badY`, `badChallenge_of_mem_badX` lift the early-round unguarded layer
  bad sets to `Layers.BadChallenge` (the `y`/`x` lemmas take the length/residual-degree guard
  hypotheses, being proved in parallel).
- Root `lake build` succeeds (20003 jobs) and `freeze.py check` is OK after these additions.

- `Assembly/LookupBridge.lean` (parallel subagent, commit c9fe6d62): chunked LogUp row bridge;
  `thetaBad_subset_badTheta_chunked`, `badTheta_chunked_subset_thetaBad` (under WidthUniform),
  `chunked_helper_merge`, `badBeta_chunked_subset_logupBetaBad[_extractEnv]`, plus the
  kernel-checked counterexample `not_logupBetaBad_subset_badBeta_chunked_at`.
- `Assembly/OpeningExplain.lean` (parallel subagent, commit 15434bf7): `polyAtSlot_spec`,
  `linPolyOf_commit`, `explainedAbs_opening`, `fCom_eq_commit_poly`,
  `pi_eq_commit_pointPolyOf` (all take `hfixSize` and `hqLimbs` explicitly).
- `Assembly/SoundCoreAux.lean`: `quotientLimbsC_eq_of_keyOf`, `x_pow_ne_one_of_not_badX`,
  `outcome_of_mem_permBetaBad`, `outcome_of_mem_permGammaBad`,
  `outcome_of_mem_chunked_badBeta`.

## 2026-12-29, W7.S6 opening assembly pieces and conditional T3 (DeepSeek V4.1 Flash)

- Integrated the parallel subagent results:
  * `Assembly/OpeningForms.lean` (115d33fb -> ca1611ea): `formsEnv_of_groupedClaimsTrue`,
    `formsEnv_of_openingGrouped_claimsTrue` (needs `hCongr` and `inst.size ≤ C.n`, `x^n ≠ 1`).
  * `Assembly/IdentityDegrees.lean` (b98f0b5a -> 1a8c0655): `flatIdentities_length_le_idBound`,
    `yGuard_of_keyOf`, `extractEnv_isPrimitiveRoot`, `flatIdentities_natDegree_le_residualBound`,
    `xGuard_of_keyOf`, `xGuard_of_keyOf_of_outerSingle_false`.
  * `Assembly/OpeningLength.lean` (f2aa9d04 -> 8984e6fb): `parse_qEvals_length`,
    `setsOf_length_eq_pointSetCount`, `qEvals_length_eq_sets`.
  * `Assembly/ClaimsLin.lean` (7aa67665 -> 9ddf8858): `claimsTrue_linEval_of_no_earlier`,
    `claimsTrue_linEval_of_polyEq`, `obstruction_7681`.
  * `Assembly/SoundCoreAux.lean`: `quotientLimbsC_eq_of_keyOf`,
    `firstSimple_index_lt_fixedCommitments` (derived `htag` from `KeyOf.selectors` and
    `TraceKey.selectors`), `x_pow_ne_one_of_not_badX`, and early-round `Outcome` wrappers.
  * `Assembly/SoundCore.lean` (77368867): `soundCore_of_pieces` — full conditional T3 assembly
    modulo C28 (schedule), C29 (`hfixSize`), C30 (residual `hdegX`), C31 (lookup width
    uniformity), C32 (equal-commitment polynomial consistency + linearisation uniqueness).
    `#print axioms` = `[propext, Classical.choice, Quot.sound]`; build succeeds; `freeze.py check`
    OK.
- Added proposals C29-C32 in `statement-changes.md`; none applied to frozen statements.

- `Assembly/GameLaws.lean` (commit 1fbca995): W7.G2b independent laws:
  `validCoeffs_length_eq`, `validCoeffs_getD_eval_eq`, `validCoeffs_getD_natDegree_lt`,
  `coeffDiff_ne_zero`, `coeffDiff_eval_eq_zero`, `coeffDiff_natDegree_lt`,
  `refProtocol_diff_root` (given `hN` and `N ≤ D + 1`), and
  `refProtocol_bad_count_badPending`/`_soundPending` from `badSets_small`.

- `Assembly/AbsConverse.lean` (parallel subagent, commit ae8da00c): `RunNoCheck`,
  `challenge_eq_open_of_runs`, `openRun_parts`, and
  `absRefinesVerify_of_linearize_open` (T1 converse conditional on the first-half stage-success
  predicate `hstage`: `linearizeAt` and `openRun`/`assertEmpty` succeed on the first-half run).
  Building the unconditional converse now requires proving `hstage` from `Abs.Accepts`
  (denominators for linearize; opening rows/code for openRun); a follow-up subagent is working on
  it in `AbsConverseFull.lean`.

- `Assembly/AbsConverseFull.lean` (parallel subagent, commit 23aa7e2f): `absRefinesVerify_full`
  proves the full T1 converse from `Abs.Accepts` (no extra hypotheses); build succeeds and
  `#print axioms` = `[propext, Classical.choice, Quot.sound]`.
- `Assembly/Headline.lean` (commit 87680eaf): added `t1_headline` (T1 both directions at
  `Layers.ofLayers` for every pending record), using `refinement_ofLayers_of` and
  `absRefinesVerify_full`. `#print axioms t1_headline` =
  `[propext, Classical.choice, Quot.sound]`.
- Four `kimi-k3.1-pro` subagents launched on separate worktrees to attack C24 (T10), C25 (T4),
  C26 (T2) and C28-C32 (T3/T7).

- C32 resolved without a frozen statement change (from the Kimi C28-C32 worktree, completed and
  fixed locally): `ClaimInconsistent`/`claimCollisionDiff` in `Assembly/AbsSound.lean`,
  `queryPoly_spec` in `Assembly/OpeningExplain.lean`, `outcome_of_claimCollision` in
  `Assembly/OpeningOutcome.lean`, and `claimPoly_linCom_of_congr` in `Assembly/ClaimsLin.lean`
  route equal-commitment/different-polynomial collisions to the existing `Outcome` root branch.
  `Assembly/SoundCore.soundCore_of_pieces` now takes only C28-C31 parameters (no `hCongr`/`huniq`);
  `#print axioms` = `[propext, Classical.choice, Quot.sound]`; `lake build
  MidfallSecurity.Assembly.SoundCore` succeeds. Added kernel-checked obstructions in
  `Assembly/BlockerExamples.lean` for C29, C30 and C31 (via `decide +kernel`; axioms only
  allowed), and proposal patches in `formal/docs/security/patches/` (C27, C29, C31) plus the
  `LookupWidthUniform`/`widthUniform_lookupRows` adapter in `Assembly/LookupBridge.lean`.

- C24 partial progress (salvaged from Kimi C24 worktree and completed locally):
  `Core/Planner.lean` defines the three-condition `KeyGaps`; `Code/Identities.lean` proves
  `partiallyEvaluate_safe_aux` (stage 3b) with no `sorry`; `Code/NoPanic.lean` now proves
  `partiallyEvaluate_safe` and `linearize_safe` from it (`#print axioms` =
  `[propext, Classical.choice, Quot.sound]`). Only `multiPrepare_safe` (stage 4) remains `sorry`
  in `Code/NoPanic.lean`; T10 still awaits owner decision C24.

- C24 stage 4 completed: `Code/MultiPrepare.lean` proves `pass1_noPanic`,
  `constructIntermediateSets_noPanic`, `buildQ_ok_of_grouping`, `lagrangeInterpolate_ok_of_nodup`,
  `fEval_safe`, `finalCom_ok`, `vCalc_ok`, `phaseA_safe`, `phaseB_safe`, `phaseC_safe` and
  `multiPrepare_safe_of_false`. `Code/NoPanic.lean:multiPrepare_safe` now delegates to it;
  `Code/NoPanic.lean` has no `sorry`, and `#print axioms noPanic_of_gaps` =
  `[propext, Classical.choice, Quot.sound]`. `freeze.py check` = OK. T10 still awaits owner
  decision C24 (the frozen statement is false as written).

- Salvaged C25 opening helpers from the Kimi worktree without touching frozen statements:
  `Opening/Abs.lean:opening_abs_residual_eval` and `Opening/Guard.lean:natDegree_residual_le`
  (`lake build MidfallSecurity.Opening.Abs MidfallSecurity.Opening.Guard` succeeds, freeze OK).
- Salvaged C26 `parse_honestMsgs` into `Completeness/C26.lean` (imported from root; build succeeds,
  no `sorry`). C26 itself remains proposed: the frozen T2 stages `linearize_ok`/`opening_run`
  are still `sorry`.

- More C25/W7.G2b salvage in `Assembly/GameLaws.lean` without statement changes:
  `validCoeffs_length`, `validCoeffs_append`, `validCoeffs_flatten`, `validCoeffs_getD_rep`
  (flattening valid bundles to `Core.Reps`-style coefficient lists) and
  `pointPolyOf_natDegree_lt`; module builds cleanly.

- Axiom check for T1 headline added to `Checks.lean`; `lake env lean MidfallSecurity/Checks.lean`
  lists only `propext`, `Classical.choice`, `Quot.sound` for every present headline
  (T1, T5, T6, T8 both, T9 both, T11, T12, BadSetsSmall).
- Saved the four Kimi subagent transcripts under `formal/docs/security/subagent-traces/`.
- Full `lake build` completes (20043 jobs); the only remaining `sorry`s are the frozen
  statements blocked on owner decisions: `Completeness/Stages.lean` `linearize_ok` and
  `opening_run` (C26), and `Assembly/Identities.lean` `identities_values` (C27).
- Remaining headlines T2 (C26), T3/T3'/T7 (C28-C31), T4/T4' (C25), T10 (C24) wait for the
  owner's decisions on the proposals in `statement-changes.md`; no further statement-changing
  work was applied. `freeze.py check` reports `freeze: OK`.

- W7.F2 `Assembly/Contract.lean` (`W7.F2`): `envOk_of_faithful` and `contract_sound` build with
  only the allowed axioms; added the module to the root `MidfallSecurity.lean` (it was not
  imported by anything). Updated the stale headline docstring to list T1 and the C24-C31
  blockers.

- W7.G2b: added `Assembly/GameLaws.refProtocol_diff_root` (the `diff_root` law for `refProtocol`
  from `ValidCoeffs`/`coeffDiff`, with degree `≤ D` when `N ≤ D + 1`) and
  `refProtocol_bad_count` (the `bad_count` law for the Reference protocol of `soundPending base`
  from `badSets_small`). Both build with only the allowed axioms; freeze OK. `block_inj` still
  waits on C25 and `core`/`pairing`/`errDeg` on the remaining assembly/C28-C31 decisions.

- W7.G2b: added `Assembly/GameLaws.openingResidual_natDegree_le` and
  `openingErrPoly_natDegree_le` (degree bounds `≤ N` for the reference opening residual and error
  polynomial from `KeyOf` and coefficient degree `< N`), reusing `openingGrouped_x3Guard`,
  `pointPolyOf_natDegree_lt` and `Opening.natDegree_residual_le`. Allowed axioms only.

- W7.G2b: salvaged and proved `Assembly/GameLaws.repsOfValidCoeffs`,
  `repsOfValidCoeffs_poly`, `refExtract_eq_extract` (concrete `Reps` from `ValidCoeffs` and
  equality of the Reference extractor with Core's `extract`), and `refProtocol_errDeg` (the
  validity-bounded `errDeg` law for the concrete `soundPending` record, `D = N`). Filed proposal
  C33 in `statement-changes.md` because frozen `ChainProtocol.Laws.errDeg` is unconditional over
  arbitrary coefficient lists and is false for the Reference instance; `Game/Protocol.lean` and
  `Game/Experiment.lean` were not modified. Allowed axioms only; freeze OK.

- W7.G2b: added `Assembly.RefAccepts` (Reference acceptance predicate: bounded inputs, scheduled
  bundles, chain challenges, zero-safe verification), `challengesOfList_chainFields` (the raw
  chain digest list reconstructs `Abstract.Abs.challenges`), and `refProtocol_pairing` (the
  `pairing` law for `refProtocol` at `soundPending base`: accepted valid runs have `errPoly.eval τ
  = 0`, using `openingErrPoly_eq_residual` outside `ClaimInconsistent` and the C32 collision
  difference root inside it). Conditional only on the explicit schedule field of `RefAccepts` and
  the fixed-commitment-size hypothesis (C28/C29); no frozen protocol statement changed. Exposed
  `Assembly.OpeningOutcome.openingErrPoly_eq_residualOrCollision` and
  `openingErrPoly_eq_residual` (removed `private`) for reuse. All `#print axioms` list only
  `propext`, `Classical.choice`, `Quot.sound`; `freeze.py check` = OK.

- W7.T2 salvage from the `kimi-c26-t2` worktree: generalised the T1 converse internals in
  `Assembly/AbsConverseFull.lean` into `identitiesOf_parts`, `denominatorsOf_parts`,
  `linearizeAt_ok_of_rows` (linearization from the individual `Abs.Accepts` rows, returning the
  observed query shape/points) and `opening_ok_of_rows` (opening from the individual rows), and
  exposed `openSteps_and_x3cut`.  These depend on no C26 statement change; the old private
  wrappers still derive the existing results.  Module builds; all public closures use only
  `propext`, `Classical.choice`, `Quot.sound`; freeze OK.

- W7.G2b: added `Assembly.GameLaws.refProtocol_core`, the `ChainProtocol.Laws.core` law for
  `refProtocol` at `soundPending base`, conditional on C28-C31 and the explicit prefix adapter
  `hbadAlign` (transporting `Layers.BadChallenge` on flat verifier prefixes to per-squeeze bundle
  prefixes).  The proof uses `soundCore_of_pieces`, `repsOfValidCoeffs_poly`,
  `refExtract_eq_extract`, and `challengesOfList_chainFields`; no frozen statement changed.  Module
  builds; `#print axioms refProtocol_core` lists only `propext`, `Classical.choice`,
  `Quot.sound`; `freeze.py check` = OK.  The remaining `refProtocol` `Laws` gaps are the frozen
  `block_inj` shape (C25), `errDeg` validity restriction (C33), and this bundle-prefix adapter.

- Owner approved C24-C33 (2026-12-30).  Applied C27, C28, C29, C30, C31, C33 and the C24/C25
  KeyOf/ChainProtocol fields; proved headlines T10 (`t10_headline`), T3 (`t3_headline`), T3′
  (`t3prime_headline`) and T7 (`t7_headline`).  Started C26: `honestSets` now sorts point sets
  in `buildQ` order (`sortById`) and `groupedOf` reads the sorted list; `honestMsgs_schedule`
  adapted and proved.  Remaining C26 work: strengthen `QueriesHonest`, replace the two false
  stages by corrected ones, and prove T2.  T4 still needs the game record and prefix adapter.

- T2 support module `Assembly/LinearizeRows.lean`: copied the row-level linearization/opening prefix of `AbsConverseFull` (through `openSteps_and_x3cut`) and `openRun_parts` under `Midfall.Security.Assembly.T2Rows`, without importing `Layers`/`Completeness.Stages`, so the T2 stage proofs can use them without an import cycle. Module builds; freeze OK; no frozen declarations changed. Also completed C26 helpers in `Completeness/C26.lean` (`denominatorsOf_exists_of_identitiesOf`, `denominatorsOf_nz`, `denominatorsOf_honest`, `identitiesOf_honest`).

- T2: trimmed `Assembly/LinearizeRows.lean` to the lower-level linearization rows (no import of
  `Layers`/`Bad`/`OpeningLength`), so `Completeness.Stages` can import it without a cycle; copied
  the honest parsing/identity/denominator helper declarations into `Completeness.Stages` with
  `_s` names.  Module builds succeeded; T2 stage sorries still to be replaced.

