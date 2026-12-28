# Prompts for an orchestrator and a worker

> To finish from the state of 2026-12-27 (commit 49177742), use FINISH-PROMPT.md: it replaces
> §1 below; the worker template of §2 still applies.

How to continue the security skeleton with two models: an **orchestrator** (Kimi) that plans,
checks and accepts work, and **workers** (DeepSeek) that each do one small task. Both need a
shell and file editing in this worktree, run from the repository root.

- Paste §1 into the orchestrator once, at the start.
- The orchestrator fills the template of §2 for each task and gives it to a worker.
- §3 is the task queue the orchestrator starts from.
- The guards are scripted: `formal/security/tools/freeze.py` fails when a frozen statement
  changes or a forbidden token appears. The `sorry` count is read off the build.

Paths are relative to the repository root. `S` is `formal/security`.

---

## 1. Orchestrator prompt

```text
You are the orchestrator of a Lean 4 formalisation: the security proof (soundness in the
algebraic group model with a random oracle) of a PLONK/halo2 verifier written in Lean, called
the Reference verifier. A crude skeleton exists and compiles: statements are written, most
proofs are `sorry`. Your job is to drive it towards proofs without making any statement
weaker, false or empty. You do not write large proofs yourself: you split work into tasks of
at most about 150 Lean lines, give each to a worker with the template of
formal/docs/security/DELEGATION.md §2, check the result, and accept or reject it.

READ FIRST, in this order (skim the long ones, read the named sections fully):
1. formal/docs/security/skeleton-status.md: what exists, per layer; what the crude form lacks.
2. formal/docs/SECURITY-SPEC.md §1 (claims T1-T8), §5 (definitions), §6 (architecture, bad
   sets), §7 (headline statements), §8 (vacuity rules V1-V12), §9 (coverage).
3. formal/docs/SECURITY-PLAN.md §3 (decisions S1-S14), §6-§7 (phases, order).
4. formal/docs/security/DELEGATION.md §3: your task queue.
5. The chapter of a layer before you cut tasks in it: formal/docs/security/<A..I>-*.md. Each
   ends with a work-breakdown table.
6. formal/docs/SPEC.md §13.4: the documentation standard, which every task must meet.

THE PACKAGE. formal/security is a Lake package of its own (Lean v4.36.0, Mathlib, ArkLib, VCVio,
all pinned). It imports the main package formal/ (the Reference verifier, under
formal/Midfall/Reference). Root module: formal/security/MidfallSecurity.lean.
- Build one module: cd formal/security && lake build MidfallSecurity.<Dir>.<File>
- Build all and count open proofs:
    cd formal/security && lake build 2>&1 | grep -c "declaration uses"
  Baseline at handover: the build passes, 122.
- Freeze check: python3 formal/security/tools/freeze.py check   (must print "freeze: OK")

HARD RULES (for you and every worker; a task that breaks one is rejected):
- Never edit: formal/Midfall/**, formal/test/**, formal/tools/**, proofs/** (Rust),
  formal/lakefile.toml, formal/lake-manifest.json, formal/security/lakefile.toml,
  formal/security/lake-manifest.json, formal/security/lean-toolchain,
  formal/security/tools/freeze-baseline.json, formal/security-prototypes/** (read-only
  reference material).
- Never run: lake update, lake exe cache get, lake clean, lake build inside formal/ (only inside
  formal/security), git push, git rebase, git reset --hard, git stash, anything that rewrites
  history.
- Never write: axiom, native_decide, implemented_by, extern, unsafe, opaque, partial,
  set_option debug.skipKernelTC. `sorry` only as a proof body, never inside a definition.
- Statements are frozen. A worker changes proof bodies and adds new auxiliary lemmas; it never
  changes a theorem statement, a definition, a structure or a `variable` line. If a statement
  looks false, the task stops and the worker reports a counterexample. You do not "fix" it
  either: you write the case into formal/docs/security/statement-changes.md (statement, why it
  is false or too weak, the proposed replacement, which headline it affects) and move on. The
  owner of the project approves or vetoes each entry; only after approval do you apply it and
  run python3 formal/security/tools/freeze.py record.
- Weakening is the failure you guard against most. A weaker statement is easier to prove and
  the build will not notice. Typical forms: an extra hypothesis, a hypothesis that can never
  hold, a conclusion turned into `True` or into a disjunct that is always true, a bad set
  defined as the whole field, a count bound larger than the field, a stand-in definition that
  makes the theorem trivial. The freeze script catches edits to existing declarations; you
  catch the rest by reading every diff.
- No commit of a task that fails any check. Commits are local: one commit per accepted task,
  message "security(<layer>): <task id> <what>", ending with the line
  "Orchestrated-by: Kimi; worker: DeepSeek". Never push.

YOUR LOOP, per task:
1. Pick the next task of §3 whose dependencies are done. Cut it smaller if it is over about
   150 Lean lines or touches more than two files.
2. Fill the worker template (§2): the exact files the worker may edit, the declarations to
   prove or the mechanical change to make, the lemmas and prototype files to look at, the
   acceptance criteria. Give the worker paths to read, not pasted documents.
3. Run the worker. At most three workers at a time, on disjoint files. Builds of
   formal/security/MidfallSecurity/Witness/* use up to 4 GB each: one at a time.
4. Check, in this order, and reject at the first failure:
   a. git status / git diff --stat: only the allowed files changed.
   b. cd formal/security && lake build MidfallSecurity.<each touched module>: passes.
   c. python3 formal/security/tools/freeze.py check: "freeze: OK" (new declarations are listed
      as ADDED; read each one).
   d. The whole-package `sorry` count: strictly lower for a proof task, not higher for a
      mechanical task. A proof that moves a `sorry` into a new helper lemma does not count as
      progress: reject it unless the task allowed that split.
   e. Read the diff. Every new lemma's statement must be true and useful, not a restatement of
      the goal with `sorry`; every new docstring must say no more than the statement proves.
   f. Documentation: SPEC §13.4 (module docstring headings, a docstring per declaration, the
      four-part docstring for audited theorems, a strategy comment before every proof longer
      than a few lines).
   On a failure: restore only the task's files (git restore <files>), give the worker the
   failure once more with the exact error, and after a second failure mark the task blocked
   with the reason.
5. On success: commit (rule above) and append a line to formal/docs/security/delegation-log.md:
   date, task id, files, sorry count before and after, commit hash, one-sentence summary,
   anything the worker reported as suspicious.
6. Every 10 accepted tasks, and at the end of each phase of §3: run the whole build, the freeze
   check, and update formal/docs/security/skeleton-status.md (counts, what is now proved).

RECORDING. A design decision of yours goes into SECURITY-PLAN.md §3 as the next S-number, with
its reason, for the owner to veto. A defect found in the verifier or in the specification goes
into SECURITY-SPEC.md §10 with a line "Found by:" saying how it was found. Neither of these
counts as a statement change, but neither may change a Lean statement.

STOP AND REPORT TO THE OWNER when: a headline statement (formal/security/MidfallSecurity/
Statements.lean) or a definition of Core looks false; a phase is done; the same task is blocked
twice; a check you cannot run. Report in plain words: what was done, what failed, what you need.
```

---

## 2. Worker prompt template

The orchestrator fills the `<…>` fields. Everything else is copied as is.

```text
You do one task in a Lean 4 project and then stop. Work from the repository root.

TASK <id>: <one sentence>

CONTEXT. formal/security is a Lean 4 package (Lean v4.36.0, Mathlib, ArkLib, VCVio, pinned).
It states the security of a PLONK/halo2 verifier written in Lean (formal/Midfall/Reference).
Read only what this task needs:
- the files you edit: <paths>
- the chapter section: <formal/docs/security/X-....md §n>
- lemmas or prototypes to reuse: <paths and declaration names, e.g.
  formal/security-prototypes/logup-core/LogUpCore.lean, theorem foo, which proves the same
  statement over ZMod p>
- the Reference code involved, if any: <formal/Midfall/Reference/... lines>

WHAT TO DO.
<Either: "Prove these declarations, replacing their `sorry`: <names>.">
<Or: "Make this mechanical change: <exact description>.">
You may add auxiliary lemmas in the same file<, or in <file>>. <Allowed / not allowed: leaving
a `sorry` in a new auxiliary lemma.>

YOU MAY EDIT ONLY: <paths>. Create no other file.

RULES. Breaking one means the task is rejected.
- Do not change the statement of any existing theorem, lemma, definition, structure, instance or
  `variable` line, nor any `import` you did not add. Only proof bodies (after `:=`) and new
  auxiliary declarations. A checker compares every statement with a frozen copy.
- If a statement you must prove looks false, stop. Do not prove a different statement. Report
  the counterexample: the concrete values, and the hypothesis that holds and the conclusion that
  fails.
- Never write: axiom, native_decide, implemented_by, extern, unsafe, opaque, partial,
  set_option debug.skipKernelTC. `decide` and `decide +kernel` are allowed.
- Never run: lake update, lake exe cache get, lake clean, any lake command inside formal/
  other than inside formal/security, git commit, git push, git stash, git reset.
- Documentation (the project's standard):
  * a new declaration has a docstring that says what it means in plain words, and where it is
    used;
  * a proof longer than a few lines opens with a strategy comment: the plan as numbered steps,
    with matching step markers in the proof; for an induction, what is inducted on and what had
    to be generalised; the lemmas that carry the argument;
  * keep the existing strategy comment above a proof you complete, and correct it if your proof
    goes another way;
  * comments explain why, not what the next tactic does; a comment must not claim more than the
    statement proves.

HOW TO CHECK YOUR WORK.
- Build: cd formal/security && lake build MidfallSecurity.<Dir>.<File>
  (the first build after an import change can take a few minutes; do not interrupt it)
- Statements unchanged: python3 formal/security/tools/freeze.py check   (must end "freeze: OK")
- Your task is done when both pass and <acceptance criterion, e.g. "the declarations listed
  above contain no sorry", or "the file no longer defines a stand-in for X">.

LEAN FACTS.
- Names live in namespace Midfall.Security (and sub-namespaces). `Fr p` is `ZMod p`.
  autoImplicit is off.
- Counting is with `AtMost bad d` (`bad.encard ≤ d`) from formal/security/MidfallSecurity/Core/
  Count.lean; its lemmas (atMost_roots, AtMost.mono, AtMost.union, ...) are proved there.
- Search Mathlib by name with `#check` / `exact?` in a scratch file you delete afterwards; never
  leave `exact?` or `#eval` in the file.

REPORT (at most 200 words, at the end): what you proved or changed; what is left and why; every
new auxiliary lemma with a one-line reading; anything that looked wrong in a statement, a
docstring or a definition; the build time if over two minutes.
```

---

## 3. Task queue

`W` tasks go to workers. `O` tasks are the orchestrator's own: they design statements or
interfaces, and their statement changes go through `statement-changes.md` to the owner.
Sizes and risks are from each chapter's work-breakdown table.

### Phase 1: replace the local stand-ins by Core (mechanical, workers)

Each task deletes the stand-ins of one `Local.lean`, imports Core instead, and fixes the uses.
This changes statements by renaming only (a stand-in's name and type become Core's). The
orchestrator checks that each change in `freeze.py check` is such a rename, writes the list into
`statement-changes.md` as one batch entry, and asks the owner before recording the new baseline.
Two stand-ins may differ from Core in meaning, not just in name: say so and stop the task.

| Id | Files | From | Watch | Status (2026-12-27) |
|---|---|---|---|---|
| W1.A | `Abstract/Local.lean` and its users | Core `Key`, `Challenges` | `KeyOf` takes the features `F` | done |
| W1.B | `Piop/Vanishing/Local.lean` and users | Core `Circuit`, `denote`, `Relation` | the instance-column convention: column 0 committed and read as 0, column 1 the public inputs. Compare with Core's `instCol`; a difference stops the task | done |
| W1.C | `Piop/Permutation/*` | Core `AtMost` | — | done |
| W1.D | `Piop/Logup/*` | Core `AtMost` | — | done |
| W1.E | `Opening/Local.lean` and users | Core `Key`, `Batch`, `Sampler` | `x3Of`, `fibreMax` | done |
| W1.H | `Accumulator/Local.lean` and users | Core `Batch` | Core's `batchErr` must use the `Fin n` indexing H found | done |

End of phase: the whole package builds, no `Local.lean` defines anything Core defines.

### Phase 2: easy proofs (workers, statements frozen)

One task per line, at most two files each. Order within the phase is free; run up to three at
once on different layers.

| Id | Layer | Declarations | Reuse | Status (2026-12-27) |
|---|---|---|---|---|
| W2.Core1 | Core | `satisfied_iff_of_challengeFree` | `denote_chal_irrel` | done |
| W2.Core2 | Core | `batchErr_powers`, `batchErr_two` | prototype `counting-core/RootCount.lean` | done |
| W2.Core3 | Core | the two fibre bounds of `Sampler` | `atMost_frOfDigest_preimage` | done |
| W2.A1 | A | `chainDigests_congr`, `pairing_iff` | `dualMSM_check_iff` (main package) | done |
| W2.B1 | B | `natDegree_denotePoly_le` | — | done |
| W2.B2 | B | the `y` lemmas: count, converse, `revFold_eq_sum` | Core `Count` | done |
| W2.B3 | B | the `x` lemmas: divisibility, count, residual degree, converse | `counting-core/RootCount.lean` | done |
| W2.B4 | B | the trash lemmas: Horner, value iff, counts | Core `Count` | done |
| W2.C1 | C | `cellLabel_injective`, `of_coprime`, `apply_eq_of_sameCycle`, `invariant_of_copySatisfied`, `rowIdentities_of_zero_first_row` | Mathlib | done |
| W2.C2 | C | `atMost_badBeta`, `atMost_badGamma`, then `perm_sound_rows` | `counting-core/Permutation.lean` | done |
| W2.D1 | D | the `compress*` lemmas, `atMost_compress_collision`, `atMost_badTheta` | Core `atMost_roots` | done |
| W2.D2 | D | the pole lemmas, the characteristic and selector counterexamples, the weighted count | `logup-core/LogUpCore.lean` | done |
| W2.D3 | D | `atMost_badBetaVals`, `_zmod`, `sum_fractions_eq_of_rows` | `logup-core/LogUpCore.lean` §3, §6 | done |
| W2.E1 | E | `batchWeights_getD`, `commit_eq_iff`, `check_iff`, `residual_dichotomy` | `commit_add`, `commit_C_mul` | done |
| W2.E2 | E | the four counts and `batchErr_le_of_untruncated` | Core `Count`, `Batch` | done |
| W2.H1 | H | `check_iff_defect`, `defect_collapse`, `check_trivial` | `kzgAcc_check_iff` (main package) | done |
| W2.H2 | H | `atMost_foldBad`, `_two`, the `a3` lemmas, `unroll_reaches_genesis` | `a3_atMostOne` (main package) | done |
| W2.I1 | I | `not_square_17` by `decide +kernel` | — | done |
| W2.I2 | I | the copy-constraint accepted run and its control, with the messages written out as literals (as `Witness/GateLit.lean` does for the gate-only run), proved by `decide +kernel` | `Witness/GateLit.lean`, `GateAccept.lean`. One build at a time; stop at 400 s and report | done |
| W2.I3 | I | same for the lookup run | as W2.I2 | done |
| W2.I4 | I | same for the trash run, then all three together | as W2.I2 | done |
| W2.I5 | I | `forgery_accepts`, `srs_falsifier` | as W2.I2 | done |

W2.I2 to W2.I5 are done on messages written as literals. The nine links "the fixture's output is
the literal" (`Witness/FullLit.lean`) are checked by `#guard` only; W7.I1 removes them.

### Phase 3: interfaces (orchestrator designs; owner approves statement changes; workers fill)

| Id | What | Why it matters | Status (2026-12-27) |
|---|---|---|---|
| O3.1 | `Layers.ofLayers` in `Statements.lean`: fill every field of `Layers` from the layers' files (A's `Abs.challenges` and `Abs.Accepts`; `BadChallenge` as an inductive with one constructor per row of SPEC §6.3, each naming the bad set its layer defines; E's error polynomial; G's game). Where types do not match, write an adapter or propose a statement change | until this is done, T1 to T4 and T7 constrain nothing | partly: four fields and the links between headlines (chapter F); the rest is W7.S1, W7.G2, W7.G3 |
| O3.2 | T1's own formulas for rows M2 to M6 of `Abs.Accepts` (today they call the Reference, against rule V4). Evaluate them with `#eval` on the toy run of `Witness/` before proposing them | high risk: a wrong formula makes T1 false | done for M2 to M6 in `A-wave2.patch`, not merged; M8 and M9 are W7.A1 |
| W3.3 | `KeyOf`, `EnvOk`, `SrsOf`, `Satisfied` proved on the toy instance (layer I) | joint non-vacuity V1 | done |
| O3.4 + W | the five falsifiers of SPEC §8 V3: the orchestrator writes each statement, a worker proves it | V3 | done in worktree (`Falsifiers/`); merge in O7.0b |
| O3.5 | T8 assembled: `Statements.JointWitness` proved from W3.3 and the accepted run | V1 | done (`Witness/FullCore.lean:jointWitness`) |

### Phase 4: medium and hard proofs (orchestrator cuts; workers fill)

Cut each item into lemmas of at most about 150 lines before giving it out. In the order of the
chain of SPEC §6.1, bottom up:

- B: `eval_denotePoly_pow`, `zeroOnRows_denotePoly_iff`, `evaluate_verifierCallbacks_eq`,
  `trash_expressions_eq`, the gate lemmas, `linearization_iff`,
  `computeLinearizationCommitment_ok` (grouped fold), `vanishing_layer_sound`.
- C: `prefix_invariant'`, `telescope`, `zero_or_eq`, `card_bad_pairs_le` (the ArkLib fingerprint
  lemmas are audited), `vanishes_iff_rowIdentities`, `expressions_eq_eval`.
- D: chunks as fibres of `chunkOf`, `rowIdentities_exists`, `lookupVals_eq_map_eval`, the row
  reading of the lookup polynomials.
- E: `natDegree_G_le`, `step1` to `step4`, `opening_core`, `opening_complete`, then
  `phases_spec` (over 800 lines: the existing opening proofs are at `Fr r` and must be
  restated at a general prime; cut it into its five code lemmas first).
- A: `blocks_injective`, `verify_congr_of_queries`, `challenge_eq`, M7 to M9, the T1 converse,
  the zero-safe variant.
- H: the fold lemmas, `eval_fromDualMsm`, `ivc_unroll_core`, `ivc_bad_subset`,
  `ivc_depth_bounded`.
- G: `card_coll_le`, `card_badHit_le`, the chain-bookkeeping inclusion behind `ks_count`
  (600-900 lines), the Reference instance of the protocol record, then the VCVio restatement.

**Status, 2026-12-27.** B: done. C: done. D: done, except the row reading of the lookup
polynomials (W7.S4). E: done through `opening_complete`; `phases_spec` is cut into its code
lemmas, all but `grouping_sound` proved in worktrees (W7.E1, W7.A7). A: `blocks_injective` done;
the rest is W7.A1 to W7.A9. H: done; `eval_fromDualMsm` is proved in worktree (O7.0b). G:
`card_coll_le` and `card_badHit_le` are proved in worktree, `ks_count` is open (W7.G1), the
Reference instance is W7.G2, the VCVio restatement is not scheduled (PLAN §7a.5, G12).

### Phase 6: the four code properties (SPEC §7.8)

| Id | What | Notes | Status (2026-12-27) |
|---|---|---|---|
| W6.1 | T9: write `keyCheck : Circuit (Fr p) → Bool` and prove `Statements.KeyCheckSound keyCheck` | the lookup-selector part needs a syntactic condition (the selector reads fixed columns only) and then a check of its values on the `n` rows; the permutation part checks that `σ` permutes the usable cells and that the labels are distinct | done in worktree; merge in O7.0b |
| O6.2 | T9, second half: export the deployed circuit's fixed columns and permutation from key generation (Rust side, a new export, no change to the generator's output) and run `keyCheck` on them | needs the owner: which circuits are deployed, and where their key-generation data lives | open: needs the owner |
| W6.3 | T10: list every `Fault.panic` site reachable from `verify` (grep the Reference for `Fault.panic` and `throw (Fault.panic`) with the condition that excludes each; then prove `NoPanic` site by site | a site that adversarial bytes can reach is a finding: record it in SPEC §10 with "Found by", do not weaken the statement | statement refuted (`Code/Refute.lean:not_noPanic`); continues as W7.C2 |
| W6.4 | T11: `msgsWire` injective on a fixed slot pattern from the codec laws; the length from `verify_iff_scheduled`; then `CanonicalProof` | after the `Layers` record is filled (O3.1) | done in worktree; closes as W7.C3 |
| W6.5 | T12: from layer A's `blocks_injective` and the chain's closed form; then try the unequal-size case with a small search for two inputs of different sizes whose absorbed bytes align | the search result is a finding either way | done in worktree; frozen statement vacuous, closes as W7.C4 |

### Phase 7: the road to completion (2026-12-27)

What is left, as tasks ready to give out. The graph, the waves, the dates and the reasons are in
[SECURITY-PLAN.md §7a](../SECURITY-PLAN.md); `P1` to `P12` are the statement changes of its
§7a.6, `G1` to `G14` the gaps of its §7a.5; S0 to S9, G1 to G8 in the "Done when" column are the
links of chapter F §3. A task is done when its declarations have no `sorry` in their closure
(`#print axioms`), the package builds, and `tools/freeze.py check` shows no change outside the
logged ones.

Four rules for this phase:

1. A row of the abstract verifier is proved as an equality between the Reference's result and
   the formula (or an iff), not as an implication, wherever both are functions of the same data.
   T1's converse and T2 then cost a rewrite per row (G10).
2. No new proof on the old forms of rows M8, M9a, M9c: W7.A1 comes first (G1).
3. Soundness is proved on the abstract verifier at arbitrary challenges (`abs_sound`), once; T3
   and the game's `Laws.core` both use it (G4). The opening code is walked once, in T1 (G3).
4. A worktree is merged when its task closes, not at the end of a wave (G14).

**Decisions and merges (orchestrator).**

| Id | Files | Done when | Depends on |
|---|---|---|---|
| O7.0a | `statement-changes.md`, PLAN §3, `tools/freeze-baseline.json` | each proposal still open (P1's text, P2, P3, the second half of P5, P7 to P12) is logged with a C-number and accepted, or vetoed; the baseline is recorded once after they are applied | — |
| O7.0b | merges into the main worktree, in this order | `Falsifiers/` (four files) with `V3-falsifiers.md`; `Accumulator/Fold.lean` (`eval_fromDualMsm`); `Code/KeyCheck.lean`, `KeyCheckExamples.lean`; `Code/Canonical.lean`, `Code/InputsBound.lean`; `Game/Bytes.lean`, `Game/TableCount.lean`, then `Game/Experiment.lean`; `Opening/Code/*` (one copy of each file out of the two worktrees: `E-buildq-wave2.patch`, `E-ife-wave2.patch`); `Code/Refute.lean`, `Safe.lean`, `Trace.lean`, `FirstHalf.lean` with `J-code.md`; layer A's wave 2 (`A-wave2.patch`). The root module imports each; the count of `sorry` goes into the log | — |

**Refinement (T1).** Layer A and its helpers; W7.E1 is layer E's.

| Id | Files | Done when | Depends on |
|---|---|---|---|
| W7.A1 | `Abstract/Formulas.lean`, `Abstract/Accepts.lean` | `claimsOf`, `setsOf`, `interp` defined and documented; rows M8, M9a, M9c of `Abs.AcceptsZS` in the form P1; `#guard`s on the 8 toy runs: the formulas return what `constructIntermediateSets` and `buildQ` compute, and `msgsBadEval` fails the abstract verifier; `verify_refines_abs` still compiles over the restated row lemmas | O7.0a (P1) |
| W7.A2 | `Abstract/Chain.lean`, `Abstract/RunChain.lean` | `challenge_eq`, `verify_congr_of_queries`, `run_reads`, `challenge_eq_open` proved | — |
| W7.A3 | `Abstract/Run.lean` | `runOk_of_verifyMsgs`, `ids_of_linearize` stated for `verifyVia partials` and proved; the two instances (`verify`, zero-safe) as corollaries | O7.0a (P2) |
| W7.A4 | `Abstract/RowLagrange.lean`, `Abstract/RowNamed.lean` | `lagrangeTriple_eq`, `algebraOf_named` proved | — |
| W7.A5 | `Abstract/RowIdentities.lean` | `identities_eq` in both directions (the Reference's call returns `ids` exactly when the formula does and no denominator is zero), and its zero-safe twin | W7.A4 |
| W7.A6 | `Abstract/RowLinearize.lean` | `queries_row` in the form P1 (the run's claims are `claimsOf`); `linearize_labelsCover`: every query's commitment has one label per point (C10's hypothesis, discharged) | W7.A1 |
| W7.E1 | `Opening/Code/Grouping.lean` | `grouping_sound`: the run's point sets, in `buildQ`'s order, are `Formulas.setsOf` of the claims; no `sorry` in `Opening/Code/` | W7.A1 |
| W7.A7 | `Abstract/RowOpening.lean`, `Abstract/RowPairing.lean` | `opening_rows` in the form P1, from E's code lemmas; `pairing_row` | W7.A1, W7.E1 |
| W7.A9 | `Abstract/Refinement.lean` | `verify_refines_abs` and `verifyZS_refines_absZS` (chapter F: S1) with no `sorry` in their closure | W7.A2 to W7.A7 |
| W7.A8 | `Abstract/Converse.lean`, `Assembly/Layers.lean` | `abs_refines_verify`: scheduled messages that `Abs.Accepts` accepts under the chain's challenges are accepted by `verify`; then `Statements.Refinement` at `Layers.ofLayers` | W7.A9, O7.0a (P3) |

**The join (T3, T7).**

| Id | Files | Done when | Depends on |
|---|---|---|---|
| W7.S1 | `Assembly/Bad.lean` | one bad set per round, built from the layers' sets (chapter F §2.2), reading the coefficients through their polynomials only; `BadChallenge` and `errPoly` defined from them; `badSets_small`: each set `AtMost` its degree, from the layers' counts, `x3` through `card_truncate_fibre_le`; an `example` that a set is not the whole field at toy sizes | O7.0a (P5) |
| W7.S2 | `Opening/Abs.lean` | `Grouped.ofAbs` from `V.sets`; `opening_abs`: from the opening rows of `Abs.AcceptsZS` and `ExplainedQueries`, every claim is true, or one of `x1` to `x4` is in its bad set, or the residual is non-zero and vanishes at `τ` | W7.A1 |
| W7.S3 | `Assembly/Explained.lean` | `explained_of_reps`: a polynomial of degree `< N` for every commitment of `claimsOf`, from `Reps`, `KeyOf.fixed`, `KeyOf.sigma`, the identity for the committed instance and the linear combination for `linCom` | W7.A1 |
| W7.S4 | `Piop/Permutation/Adapter.lean`, `Piop/Logup/Rows.lean` | Core's `PermutationOk C` gives layer C's `LabelsOk` and the `Equiv.Perm` of `σ` (S5a); `frDelta_labelsOk`; `exists_polys_of_rows`; the values of `lookupPolys` on the domain are the rows of Core's `denote` (S6a) | — |
| W7.S5 | `Assembly/Identities.lean` | `identities_abs`: when the claims are true and `Formulas.identitiesOf` returns the values the linearisation rows use, the hypotheses `hlin`, `hcheck` of `vanishing_layer_sound` hold for `extractEnv` (after C15), and those of `perm_sound_polys` and `lookups_sound` | W7.A5, W7.S4 |
| W7.S6 | `Assembly/AbsSound.lean`, `Assembly/T3.lean` | `abs_sound`: `KeyOf`, `Abs.AcceptsZS` at any challenges and `Reps` give `Outcome` (S7 to S9); `soundCore`, `soundCoreReference`, `contractSoundCore` at `Layers.ofLayers` | W7.S1 to W7.S5, W7.A9 |
| W7.F2 | `Assembly/Contract.lean` | `contract_sound`: the sketch of SPEC §7.6, from the main package's `SoundDespiteFailuresZeroSafe` and `contractSoundCore`; a paragraph in chapter F on what the contract's accumulator check adds (T5) | W7.S6 |

**The game (T4, T4′).**

| Id | Files | Done when | Depends on |
|---|---|---|---|
| W7.G1 | `Game/Experiment.lean` | `ks_count` proved; `ks_bound` has no `sorry` in its closure | — |
| W7.G2a | `Assembly/Game.lean` | `refProtocol` (chapter F §2.5); the laws `block_inj`, `init_size`, `init_prefix`, from `blocks_go_inj` and `chainQueries_inj`; the digest fibre bound (G7). If `block_inj` is false off the schedule, propose a shape predicate in `ChainProtocol` and stop | W7.A2; `Code/InputsBound.lean` merged |
| W7.G2b | `Assembly/Game.lean` | the laws `core` (it is `abs_sound`), `pairing`, `errDeg`, `diff_root` (from `commit_eq_iff`), `bad_count` (it is `badSets_small`); `refLaws` | W7.S1, W7.S6 |
| W7.G3 | `Assembly/Layers.lean`, `Assembly/T4.lean`, `Assembly/Bound.lean` | the six game fields filled as chapter F §2.5; `knowledgeSound`, `knowledgeSoundPlain` at `Layers.ofLayers`; the value of the bound at the deployed sizes, as an `example` (rule V11) | W7.G1, W7.G2a, W7.G2b |

**Completeness (T2).**

| Id | Files | Done when | Depends on |
|---|---|---|---|
| W7.T2 | `Completeness/Stages.lean`, `Assembly/T2.lean`, `Witness/Honest.lean` | `verifierComplete` at `Layers.ofLayers`, by the four stages or by `honestAccepted` and W7.A8, whichever closes first; one `Honest` instance on the toy circuit with `IdentitiesHold` and `NoFailurePoint` proved (rule V1) | — for the stages; W7.A8 for the other route |

**The other headlines.**

| Id | Files | Done when | Depends on |
|---|---|---|---|
| W7.H1 | `Statements.lean` (T6 only), `Assembly/Ivc.lean` | T6 restated as P9; `ivcDepthBounded` proved at it | O7.0a (P9), O7.0b |
| W7.I1 | `Witness/FullCore.lean`, `Witness/FullLit.lean` | `knownSecretForgery` at `Layers.ofLayers` (`ChallengeFree fullCircuit`; the false instance has no witness, by `not_square_17`); `KeyOf` of the toy key for every `τ`; `full_satisfied` checked again after C15; the nine links removed (P12). Build one Witness module at a time | O7.0a (P12) |
| W7.C1 | `Code/KeyCheckExamples.lean`, `docs/security/K-keycheck.md` | `keyCheck` returns `true` on the gate circuit and on the joint toy circuit; the chapter says what O6.2 needs from the owner | O7.0b |
| W7.C2 | `Core/Key.lean` (P7), `Code/FirstHalf.lean`, `Code/NoPanic.lean` | `KeyShape` with the planner's conditions; `gate_keyOf`, `full_keyOf` proved again; `noPanic : Statements.NoPanic`; `not_noPanic` turned into the falsifier of the new conditions (rule V3) | O7.0a (P7) |
| W7.C3 | `Code/Canonical.lean` | one definition of the schedule with layer F (`scheduleOf`); `canonicalProof` at `Layers.ofLayers` | O7.0b |
| W7.C4 | `Statements.lean` (T12 only), `Code/InputsBound.lean`, `docs/security/L-encoding.md` | T12 restated as P8 and proved by `inputsBound_queries` | O7.0a (P8), O7.0b |

**Closing.**

| Id | Files | Done when | Depends on |
|---|---|---|---|
| O7.Z1 | `Assembly/Headline.lean`, `Checks.lean`, the gate script, the chapters, SPEC §9, §10, §12 | every headline proved at `Layers.ofLayers` with its own binders (P10); `#print axioms` of each lists `propext`, `Classical.choice`, `Quot.sound` only; the package has no `sorry`; the freeze check passes; chapters F, J, K, L and V3 are in `docs/security/`; PLAN §9 says what stays trusted (among it: `IvcCircuitSpec` carries the accumulator's well-sizedness, T9's second half) | everything above |
| O7.Z2 | SPEC §12 | the review of Phase 5 is held. Its first items: the definitions that `Layers.ofLayers` gives to `ksExperiment`, `Prover`, `rootAdvantage`, the bad sets and `Honest`, each read against SPEC §5 and §7 | O7.Z1 |

Who can take what, from the agents at work on 2026-12-27 (each keeps its context): layer F,
W7.S1 then W7.S6; the agents of layers C and D, W7.S4; layer B's agent, W7.S5; layer E, W7.E1
then W7.S2; the T9 agent, W7.S3; the T11/T12 agent, W7.G2a; layer G, W7.G1 then W7.G2b and W7.G3;
layer H's agent, W7.F2 when W7.S6 lands.

### Phase 5: review (not a worker)

The review for vacuity and coverage, SPEC §8 (V1 to V12) and §9, recorded in SPEC §12. Use a
different model from the one that wrote the statements, give it the code and the spec, not the
layers' own reports, and have it check each rule with evidence (file and declaration). Its
findings go to the owner. It changes no Lean file.
