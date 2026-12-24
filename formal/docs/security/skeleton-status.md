# State of the skeleton when its agents stopped (2026-12-24, about 03:31)

All twelve agents that were writing the skeleton and the prototypes stopped at the same moment:
the monthly spend limit for Fable was reached (it resets on 2026-12-27 at 14:00, Paris time). Their
conversations are kept, so each can be resumed from where it stopped once the limit resets; the
main session holds the list of which agent was doing what. Each layer can also be restarted from
scratch: its exact task is in [research/00-layer-briefs.md](research/00-layer-briefs.md), after the
shared [research/00-skeleton-brief.md](research/00-skeleton-brief.md).

**Everything below is on disk inside this worktree. Nothing is committed.**

## What exists, and whether it compiles

Checked at 03:33 with `lake build` in `formal/security` (skeleton) and `lake env lean` in `formal`
(prototypes).

| Work | Files | State |
|---|---|---|
| Core | `security/MidfallSecurity/Core/Count.lean` (458 lines) | compiles, no `sorry`: the counting interface `AtMost` and 21 lemmas ([core-status.md](core-status.md)). `Sampler`, `Batch`, `Circuit`, `Relation`, `Key`, `Challenges`, `Examples` not started. |
| A. Refinement | none | not started on disk |
| B. Gates, trash, quotient | `security-prototypes/B-vanishing/t0.lean` (scratch) | not started on disk |
| C. Permutation | `Piop/Permutation/Local.lean` (100), `Piop/Permutation/ArkLibAudit.lean` (57) | both compile, no `sorry`. The audit shows the ArkLib lemmas `PermutationFingerprint.*`, `AffineFactorBadChallenge.*`, `CyclicProduct.*` depend only on the standard axioms. |
| D. LogUp | `Piop/Logup/Local.lean` (134), `Piop/Logup/Core.lean` (373) | both compile, no `sorry`: `logNum`, `eval_neg_logNum`, `crossPoly`, `netWeight_eq_of_crossPoly_eq_zero` (the core lemma), `atMost_eval_crossPoly_eq_zero`, `eval_crossPoly_eq_zero_iff`. |
| E. Opening | `security-prototypes/E-opening/Probe.lean` (scratch) | not started on disk |
| G. Games | none | not started on disk |
| H. Accumulator | none | not started on disk |
| P1. Package, kernel audit | the package `security/`; `security/MidfallSecurity/Audit/*.lean`; report [research/P1-package-and-arklib-audit.md](research/P1-package-and-arklib-audit.md) §1-2 | the package builds. `Audit/KzgBridge.lean` was mid-edit and does **not** compile (four type errors, one unknown constant). Report §3-5 not written; the raw audit output is in `security-prototypes/_agent-scratch/arkaudit.log` and `audit1.log`. |
| P2. Accepted toy run | `security-prototypes/toy-accept/` (Base, Gate, GateLit, Full, eight attempt files); report [research/P2-toy-accepted-run.md](research/P2-toy-accepted-run.md) §0-4 | `Base.lean` compiles. `Gate.lean` and `Full.lean` import `ToyAccept.Base` and need it compiled to an `.olean` first (report §1); not re-run here. §4 of the report records `verifyMsgs … = .ok ()` proved by `decide +kernel` for the gate-only circuit, and the control. §5-8 (full circuit, conclusions) not written. |
| P3a. LogUp core | `security-prototypes/logup-core/LogUpCore.lean` (879); report [research/P3a-logup-core-lemma.md](research/P3a-logup-core-lemma.md) | one error at line 610 (a `decide` that does not reduce, in an example being written); everything before it compiles. An earlier copy is `security-prototypes/_agent-scratch/LogUpCore.backup1.lean`. |
| P3b. Counting core | `security-prototypes/counting-core/` (RootCount, Permutation, Telescope, BadCount); report [research/P3b-counting-core-lemmas.md](research/P3b-counting-core-lemmas.md) | all four files compile with no `sorry`. The report's results section was not written. |

## Other files kept

- `security-prototypes/_agent-scratch/`: the agents' working files from the session's temporary
  directory, copied here because that directory is not durable. Build and audit logs, the kernel
  timings of P2 (`K*.out`), check files, two small scripts. The third-party repositories that the
  research agents had downloaded there (about 500 MB) were not copied.
- `docs/security/research/`: the thirteen research reports, complete.

## What is still owed

From the original request: the compiled statements of Core, A, B, E, G, H and I; the chapters A to
I; the headline statements assembled in `Statements.lean`; the specification updated with the
compiled text; the review for vacuity and coverage (SPEC §12).
