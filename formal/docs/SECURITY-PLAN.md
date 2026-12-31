# Security of the Reference verifier: plan

Status: draft for review. Base: `41295e8a`. What is to be proved is in
[SECURITY-SPEC.md](SECURITY-SPEC.md); this document says in what order, by which technique, at
what cost, and what can go wrong. It follows the layout of [PLAN.md](PLAN.md).

For proposed changes after `3a936316`, see the [specification repair plan and checked Lean
examples](security/repair-plan/README.md). It covers the public experiment, quantitative bound,
Rust correspondence, Solidity generation, deployment and recursion.

## 1. What is delivered

| Result | Kind | Says |
|---|---|---|
| T1 Refinement | proved, exact | `Reference.verify` returns `ok` exactly when the abstract verifier accepts the decoded messages. |
| T2 Verifier-side completeness | proved | Polynomials satisfying the identities make `Reference.verify` return `ok`. |
| T3 Deterministic soundness core | proved, for every hash | Accept implies: the extracted table satisfies the circuit, or a challenge is in its bad set, or the setup secret is a root of an explicit polynomial. With the counts of the bad sets. |
| T4, T4′ Knowledge soundness | proved, in the algebraic group model with a random oracle | A probability bound with a named reduction to the root game. |
| T5 Deferred-check soundness | proved | A passing fold implies each folded claim passes, up to a counted set of scalars. |
| T6 Depth-bounded recursion | proved, conditional | Unrolling of an accepted chain, under two named hypotheses and per-level errors. |
| T7 Contract corollary | proved, with exclusion A3 | The contract returning `true` implies T3's conclusion. |
| T8 Non-vacuity | proved examples | An accepted toy proof checked by the kernel; a falsifier per hypothesis. |
| Trust table, glossary, findings | maintained throughout | SPEC §4.2, §10, §11. |
| Gate | run in CI | No `sorry`, no extra axiom in the closure of any headline; every used library theorem audited by `#print axioms`. |

What is delivered **now**, with this plan: the specification, its per-layer chapters, and a
skeleton in `formal/security/` in which every definition and statement type-checks against the
Reference verifier and the proofs are `sorry`, each `sorry` one named task of §6.

## 2. Fixed points

- **Base:** `41295e8a` (tip of `claude/solidity-verifier-lean4-review-f84076`). The pin of the Rust
  is unchanged, `33281c58`.
- **Toolchain:** Lean 4.36.0, mathlib `fc4f59e5`, ArkLib `608f550b`, with the VCVio and CompPoly
  revisions of `formal/lake-manifest.json`.
- **Profiles:** deployed (`truncatedChallenges` on, `committedInstances` on, no dummy queries)
  and untruncated (the same with `truncatedChallenges` off).
- **Your answers of 2026-12-24** are in SPEC §2.1.
- **Nothing under `formal/Midfall`, `formal/test`, `formal/tools` or `proofs/` is changed by this
  track.** The Rust generator and the Rust verifier are never changed (standing rule).

## 3. Decisions taken without asking

You asked that work proceed on my judgement and that each decision you did not take be listed
for veto. These are numbered `S1` onward here; one entry in [PLAN.md](PLAN.md) §3 points to this
list. The summary table is SPEC §2.2.

S1. **The security track is its own Lake package, `formal/security/`** (2026-12-24, my decision,
    for veto; a new directory, no existing file changed).
    - **Why:** `tools/gates.py` forbids `sorry` under `formal/Midfall`, requires every file to be
      imported by the root, and fingerprints `Midfall/Spec` and `Midfall/Reference`. A skeleton
      cannot live there. The track also imports ArkLib and VCVio modules that the main build never
      compiles.
    - **What:** the pattern of `formal/extraction/lean`: `packagesDir = "../.lake/packages"`, the
      main package required by path, namespaces `Midfall.Security.*`, root module
      `MidfallSecurity`.
    - **Rejected:** inside `Midfall/`. It would put ArkLib into every build and need changes to
      the gate and to trusted files.
    - **Consequence:** a second manifest to keep equal to the first. When the proofs are done the
      package can stay separate or be folded in; that is one later decision.

S2. **Soundness is a deterministic core plus a probability wrapper** (2026-12-24, my decision, for
    veto; shapes T3 and T4).
    - **Why:** every existing statement is "for every hash" and the contract theorems compose by
      modus ponens. A random-oracle statement cannot be "for every hash". The core keeps the house
      form and carries all the mathematics; the wrapper is one generic theorem.
    - **Rejected:** one monolithic game-based theorem. It would not compose with the contract
      theorems and would put every algebraic argument inside a probability monad.

S3. **Errors are counts of bad challenge values** (2026-12-24, my decision, for veto).
    - **Why:** the challenges are not uniform (a digest reduced modulo `r`; some cut to 128 bits).
      A count holds for any distribution.
    - **Consequence:** one lemma turns a count into a probability, with the factor
      `⌈2^256 / r⌉ = 3`.

S4. **T3 is proved for the zero-safe verifier** (2026-12-24, my decision, for veto).
    - **Why:** the contract accepts calls on which the Rust verifier panics (exclusion A1), and
      [contract-improvements.md](contract-improvements.md) A1 lists as not proved "that the
      zero-safe verifier is sound as a proof system on such a call". This closes it.
    - **Consequence:** the LogUp lemma is stated with denominators that may be zero.

S5. **`batchErr` is a defined number, not a hypothesis** (2026-12-24, my decision, for veto;
    SPEC §5.3, §10.1).
    - **Why:** no proof bounds the cut powers for three or more terms. A hypothesis that might be
      false makes theorems vacuous without anyone noticing. A defined number cannot.
    - **Consequence:** the deployed profile's numeric bound is conditional on the number's value,
      and the documents say so at each figure.
    - **Not claimed:** that the number is small.

S6. **Hardness is an inequality with a named reduction to the root game** (2026-12-24, my
    decision, for veto).
    - **Why:** an assumption "for every adversary the advantage is small" is false as a Lean
      proposition (ArkLib proves this of its own assumptions).
    - **Not formalised:** root finding, which links the root game to the `(N,1)` discrete-logarithm
      problem. It is cited.

S7. **The extractor is straight-line** (2026-12-24, my decision, for veto).
    - **Why:** in the algebraic group model the witness is read off the coefficients. No rewinding
      and no forking lemma is needed.
    - **Rejected:** special soundness with tree extraction. It answers the criticism of the model
      but needs expected-time machines and newer assumptions.

S8. **The Fiat-Shamir step is proved locally for the unlabelled hash chain** (2026-12-24, my
    decision, for veto).
    - **Why:** no published or library theorem covers it (SPEC §10.3).

S9. **The ArkLib pin stays at `608f550b` for now; moving it is trial X6** (2026-12-24, my
    decision, for veto).
    - **Why:** upstream now proves KZG extraction in the algebraic group model and a Fiat-Shamir
      theorem, on the same Lean and mathlib. But for uniform challenges and whole-prefix hashing;
      it deleted the file that defines `PrimeOrderWith`, which the Reference imports and 103
      files use; and it gives no compatibility guarantee.
    - **Consequence:** the opening layer and the chain lemma are local work unless X6 succeeds.

S10. **T6 takes per-level soundness errors as hypotheses** (2026-12-24, my decision, for veto).
    - **Why:** an adversary built from an extractor is not algebraic, so T4 does not apply below
      the top level, and a circuit hypothesis stated relative to a random oracle cannot be
      satisfied. No paper proves recursion in the algebraic group model.
    - **Not claimed:** that the hypotheses hold for the deployed circuits.

S11. **`Features` stay a parameter; two profiles get corollaries** (2026-12-24, my decision, for
    veto).

S12. **`dummyQueries = false` and `committedInstances = true` are hypotheses** (2026-12-24, my
    decision, for veto). They are the deployed values; each changes the protocol.

S13. **`KeyOf` is new; the unused `VerifyingKey.WellFormed` is left alone** (2026-12-24, my
    decision, for veto). Its `singlePhase` field forbids user challenges, against your answer
    U6, and no theorem uses it. It is not edited (it is under `Midfall/Reference`).

S14. **Sub-agents on this track run on Fable** (2026-12-24, your instruction "always use
    fable"). Thirteen research agents first launched on Opus 5.6 were stopped by that model's
    safeguards on cryptanalysis topics; nothing of their work was kept or redone by hand.

S15. **The proof waves run in worktrees, one agent per layer, on the session model while Fable
     is out of budget** (2026-12-27, your instruction "carry out the plan, use multiple subagents
     in worktrees"; Fable resets on 2026-12-27 at 14:00 Paris, the first wave started at 10:14).
     Each agent hands back a patch (`security-prototypes/_handoff/<layer>.patch`); the main
     session applies them, runs the whole build and the freeze check, and commits.

S16. **The main session accepts rename-only statement changes itself.** Phase 1 of
     [security/DELEGATION.md](security/DELEGATION.md) replaces each layer's local stand-ins by
     Core's definitions, which changes frozen statements by renaming only. The main session
     checks each change in the freeze report, lists them in
     [security/statement-changes.md](security/statement-changes.md) as applied, and records the
     new baseline. Any other statement change waits there for your approval.

S17. **Four properties of the code join the track** (2026-12-27, your answer "Add all four"):
     T9 (the key conditions, by a checker proved sound and run on the deployed circuit), T10 (no
     panic on adversarial input), T11 (one accepted encoding per proof), T12 (public inputs bound
     by the chain). SPEC §7.8; tasks in phase 6 of [security/DELEGATION.md](security/DELEGATION.md).
     They are new declarations, so no frozen statement changed.

S18. **Layer A may change two of its own statements in wave 2** (2026-12-27, main session, working
     autonomously at your request; veto by reverting). (a) Layer A's local `KeyShape` stand-in
     is replaced by Core's `KeyShape`, which adds `TraceKey.rows`: with the stand-in, a key with
     `n = 0` makes the run's `x^(n−1)·x` differ from `Abs.Accepts`'s `x^n`. A phase-1-style
     rename, and T1 (in `Statements.lean`) already uses Core's notions. (b) Rows M2 to M6 of
     `Abs.Accepts` are rewritten with layer A's own formulas (`Abstract/Formulas.lean`, checked
     by `#eval` on 8 toy runs), as rule V4 requires: today they call the Reference's own
     functions, which would make T1 partly circular. Both are logged in statement-changes.md by
     the main session at merge.

S19. **The second wave runs on the session model until Fable is available** (14:00 Paris), then
     on Fable, as the standing instruction says. Agents whose layers wave 1b is changing (E,
     Core, B, C) are resumed rather than replaced, so they keep their context.

S20. **Proposal C10 accepted without waiting** (2026-12-27, main session, working autonomously;
     veto by reverting). `phases_spec` gains the hypothesis that every queried commitment's terms
     are labelled, and names the run's grouping. Reason: without it the lemma is false
     (`buildQ` drops unlabelled terms) and the restated `opening_sound` cannot use it. Safety: the
     assembly must discharge the hypothesis from `KeyOf` and the run; if it cannot, the change is
     reverted and reported. statement-changes.md §C10.

S21. **Proposal C11 accepted without waiting** (2026-12-27, main session, working autonomously;
     veto by reverting). The game's mismatch event is restricted to real rounds: past the last
     round the query defaults to the empty string, which made `ks_count` unprovable (layer G's
     concrete instance in statement-changes.md §C11). A correction inside layer G; no headline
     changes.

S22. **Proposal C12 accepted without waiting** (2026-12-27, main session, working autonomously;
     veto by reverting). The abstract verifier's opening rows are tied to the messages: the
     claims, the point sets and the interpolants are the formulas, not free. Without it T1's
     converse is false (layer A's counterexample on a rejected proof) and the forward direction
     says nothing about the opening; it is the kind of gap rule V4 is meant to catch.
     statement-changes.md §C12.

S23. **Proposals C13, C14, C15 accepted without waiting** (2026-12-27, main session, working
     autonomously; veto by reverting). The assembly's three changes, each in its more general
     form: the reduction's advantage takes the key and environment (C13); the bad sets and the
     error polynomial take the environment (C14), instead of pinning `numBits` in `EnvOk`;
     `extract` reads advice by schedule position (C15), instead of assuming phase order of the
     key. Layer F is allowed to edit `Statements.lean` for C13 and C14 only.

S24. **Proposal C16 accepted without waiting** (2026-12-27, main session, working autonomously;
     veto by reverting). T2's hypotheses take the environment, the profile and the key, because
     the honest messages' layout depends on the profile; without it T2 can only be vacuous.
     Applied with C13 and C14 by one agent (layer F), so that one agent edits `Statements.lean`.

S25. **Proposal C17 accepted without waiting** (2026-12-27, main session, working autonomously;
     veto by reverting). T12's collision is taken among the runs' own hash inputs, which makes
     it say something (as written, pigeonhole proves it for any digest function, rule V2); the
     schedule hypothesis replaces the size one; the inputs-only form is kept as a second
     conjunct, because "a challenge cannot be reused for other public inputs" is the property
     the owner asked for and it needs no schedule.

S26. **The plan review's proposals accepted** (2026-12-27, main session, working autonomously;
     veto by reverting). §7a.6: P1 is the text of C12; P2 stays inside layer A (S18: its run
     lemmas take the `partials` of `verifyVia`, so T3's zero-safe run is refined too); P3 is
     C18, P5's second half C19, P9 C20, P10 C21, P11 C22, P12 C23 (P4, P6, P8 were C16, C13,
     C17). P7 (T10's key conditions) waits for the T10 agent's report. Also accepted:
     - G12: T4 is delivered as the count over lazy tables layer G proved, not in VCVio's
       probability monad (a deviation from U8, the fallback of §8); a VCVio restatement is
       optional follow-up.
     - G11: T9 stays at its first half until the owner says whether to export the deployed
       circuits' fixed columns from key generation (no generator change).
     - G14: from now on a worktree is merged when its task closes.
     All statement edits in `Statements.lean` go through one agent (layer F).

## 4. Who does what

| Work | Model |
|---|---|
| Statements, the shared definitions, the first lemma of each kind, assembly, every review | Fable 5.2 |
| Repeating an established lemma pattern, refinement stages, examples | Fable 5.2 (see S14) |
| Approving the definitions of SPEC §5 and the statement file; deciding S1 to S13; checking `SelectorsLinear` on the deployed circuits | you |

## 5. Structure

### 5.1 Design rules

1. **One relation, one key predicate, one abstract verifier.** A second definition of any of them
   is a defect.
2. **Definitions and proofs apart.** What a reader must check is in `Core/`, `Abstract/` and
   `Statements.lean`. Nobody needs to read `Proofs/`.
3. **Counts, not probabilities, below the game layer.** Only `Game/` imports VCVio.
4. **Each bad set is a function of the prefix.** Its type says what it may depend on.
5. **Every hypothesis record has an instance and a falsifier.**
6. **The Reference is never edited.** A fact about the port is a lemma on this side.
7. Files of at most 500 lines, proofs of at most 100, the documentation standard of
   [SPEC.md](SPEC.md) §13.4.

### 5.2 Tree

```
formal/security/
  lakefile.toml  lake-manifest.json  lean-toolchain
  MidfallSecurity.lean              root
  MidfallSecurity/
    Statements.lean                 the headlines T1 to T7 as propositions        (trusted)
    Headline.lean                   one line per headline, pinning its proof      (trusted)
    Checks.lean                     #print axioms of each headline and of each library theorem used
    Core/                           SPEC §5: Count, Sampler, Batch, Circuit, Relation, Key,
                                    Challenges, Examples                          (trusted)
    Abstract/                       the abstract verifier, the chain, T1          (definitions trusted)
    Piop/Vanishing/                 gates, trash, y, x, linearisation
    Piop/Permutation/
    Piop/Logup/
    Opening/                        the four opening rounds, the pairing step
    Sound/  Complete/               assembly: T3, T2
    Game/                           oracle, algebraic adversary, root game, chain lemma, T4
    Accumulator/                    T5, T6
    Witness/                        toy group, toy circuit, accepted run, falsifiers: T8
    Audit/                          kernel audit of library theorems
formal/docs/
  SECURITY-SPEC.md  SECURITY-PLAN.md
  security/A-refinement.md … I-nonvacuity.md      one chapter per layer
  security/research/                               the reports behind the chapters
```

### 5.3 Import layers

`Core` imports Mathlib and the Reference's types. `Abstract` imports `Core` and the Reference.
`Piop/*` and `Opening` import `Core` (and the Reference only in their bridge files).
`Sound` and `Complete` import all of these. `Game` imports `Core`, VCVio and nothing of `Piop`.
`Accumulator` imports `Core`, `Opening`'s interface and the Reference's accumulator.
`Statements` imports definitions only. The contract corollary is the single file that imports
`Midfall.Statements`.

### 5.4 Standard techniques, one per need

| Need | Technique | Source |
|---|---|---|
| Roots of a polynomial in a set | `Polynomial.card_roots'` and a `Finset.filter` bound | Mathlib; prototype P3b |
| Two challenges at once | two stages (bad first challenge, then bad second for a good first); Schwartz-Zippel only for the joint count | Mathlib; prototype P3b |
| Vanishing on the domain | divisibility by `X^n - 1` through the nodal polynomial | Mathlib, CompPoly |
| Logarithmic derivatives | the multiplied-out numerator evaluated at a pole; no rational functions | chapter D; prototype P3a |
| Grand product | multiset equality from equal products of linear factors | ArkLib `PermutationFingerprint` if its closure is clean, else local |
| Batching by weights | `batchErr`; root counting for true powers | Core |
| Executable to mathematical | the existing bridges (`interp_eval`, `batchInvert_eq`, `lagrangeTriple_eq`, `verify_iff_msgs`, `prepareMsgs_ok_iff`) | `Midfall/Proofs`, chapter A |
| Count to probability | fibre count of `frOfDigest` | Core |
| Random oracle | lazy sampling and bad-query bounds | VCVio |
| Algebraic adversary | coefficients in the adversary's output and query types | chapter G |

### 5.5 Size budget

Sizes are judgement until the chapters' work breakdowns replace them (§6 gives them per phase).
Research estimates: polynomial layer 5,000 to 8,000 lines; opening and pairing step 3,500 to
5,500; hash chain and games 2,500 to 4,000; refinement 3,000 to 5,000; accumulator 1,500 to
2,500; witnesses and examples 1,000 to 2,000. Total 17,000 to 27,000 lines of Lean. For scale,
the existing `Midfall` library is about 32,000 lines for `Reference` and `Spec` alone.

## 6. Phases

Every phase has three exit checks that are not repeated: **Documented** (the standard of SPEC.md
§13.4), **Findings logged** (in SPEC §10 with "Found by", and in
[contract-improvements.md](contract-improvements.md) when they concern the contract),
**No silent weakening** (a statement changes only by a logged decision).

Sizes: S under 500 lines, M 500 to 1,500, L 1,500 to 4,000, XL above.

### Phase S0. Skeleton and approval of the definitions

- **Goal:** every statement of the SPEC type-checks; T3, T2 and T7 are *derived* in Lean from the
  per-layer statements with no `sorry` of their own.
- **Deliverables:** `formal/security/` skeleton; chapters A to I; `Checks.lean` listing the
  axioms of each headline (at this stage `sorryAx` and the three standard ones).
- **Exit:** the package builds; the derivations of the headlines contain no `sorry`; the review
  of SPEC §12 is filled; **you approve SPEC §5** (review point RS1, which stops the work).
- **Size:** L (done with this plan, except your approval).

### Phase S1. Core and counting

- **Deliverables:** `Core/` proved: counting lemmas, `digestMult`, `batchErr_powers`,
  `batchErr_two`, the relation's basic lemmas, `Core/Examples.lean`.
- **Exit:** no `sorry` in `Core/`; the toy circuit satisfies and falsifies each field of
  `Satisfied`.
- **Depends on:** RS1. **Size:** M.

### Phase S2. Non-vacuity first

- **Goal:** before any soundness proof, a kernel-checked accepted run.
- **Deliverables:** `Witness/`: toy group and codec, toy circuit with a gate, a copy constraint,
  a lookup and a trash argument, `KeyOf` proved, an honest proof built by a test fixture,
  `Reference.verify … = .ok ()` as a theorem, one flipped evaluation rejected, the forgery with a
  known secret.
- **Exit:** the theorems are checked by the kernel with no `native_decide`; V1, V2, V7 of SPEC §8
  hold.
- **Depends on:** S1. **Size:** M. Prototype P2 measures feasibility.

### Phase S3. Refinement (T1)

- **Deliverables:** `Abstract/` proved, stage by stage (M0 to M9e of chapter A), for
  `Reference.verify` and the zero-safe verifier.
- **Exit:** T1 closed with only the standard axioms; the table "every field read is pinned or
  irrelevant" (V5) complete.
- **Depends on:** S1. **Size:** L to XL. Much is reuse of `Midfall/Proofs`; chapter A says which
  stages are reused and which are new.

### Phase S4. The polynomial layer

Three parts in parallel, each ending in "the identities vanish on the domain implies the
relation's field, or a challenge is bad", with its count and its completeness direction.

- **S4a Gates, trash, `y`, `x`, linearisation** (chapter B). **Size:** L.
- **S4b Permutation** (chapter C). **Size:** L.
- **S4c LogUp** (chapter D). **Size:** L.
- **Exit:** each part has no `sorry`; each falsifier of V3 is a Lean example.
- **Depends on:** S1.

### Phase S5. Opening and the pairing step

- **Deliverables:** `Opening/` proved: the dichotomy at the final equation, the four rounds as
  counts, the completeness direction (chapter E).
- **Exit:** no `sorry`; the untruncated corollary has every count polynomial; the deployed
  corollary is in terms of `batchErr`.
- **Depends on:** S1. **Size:** L.

### Phase S6. Assembly (T2, T3, T7)

- **Deliverables:** `Sound/`, `Complete/`, the contract corollary.
- **Exit:** T2, T3, T7 closed; review point RS2 (the statement file is final).
- **Depends on:** S3, S4, S5. **Size:** M (the derivations exist from S0).

### Phase S7. Games (T4, T4′)

- **Deliverables:** `Game/` proved: the generic chained-hash theorem, representation
  uniqueness, the chain bookkeeping lemma, the reduction, the instance for the Reference
  verifier, the numeric bound for both profiles.
- **Exit:** T4 closed; the bound evaluated for the deployed key with `batchErr` symbolic.
- **Depends on:** S1 for the generic part (it can start early), S6 for the instance. **Size:** L.

### Phase S8. Accumulator and recursion (T5, T6)

- **Deliverables:** `Accumulator/` proved (chapter H).
- **Exit:** T5 closed for two-input and for untruncated folds; T6 closed with its hypotheses
  shown satisfiable on a toy inner verifier.
- **Depends on:** S1, S5's interface. **Size:** M to L.

### Phase S9. Gate and trust documents

- **Deliverables:** a gate step for the package (on the pattern of `tools/gates.py`'s
  `extraction()`), `Checks.lean` clean, the trusted-definitions list for this track, the
  glossary entries, the register entries.
- **Exit:** CI runs the gate; RS3.
- **Size:** S.

## 7. Order, trials and review points

### 7.1 Order

```
RS1 ──► S1 ──► S2
          ├──► S3 ─────────┐
          ├──► S4a S4b S4c ├──► S6 ──► RS2 ──► S9 ──► RS3
          ├──► S5 ─────────┘     │
          ├──► S7 (generic) ─────┴──► S7 (instance)
          └──► S8
```

### 7.2 Trials

A trial ends at a theorem with no `sorry`, only the standard axioms and no hypothesis that
hides the difficulty. If it fails, or costs more than twice its estimate, it stops and the
design is revised before anything is built on it.

| # | Trial | Question it answers | State |
|---|---|---|---|
| X1 | The package builds against the Reference; ArkLib and VCVio theorems audited by the kernel | Can the track live outside `Midfall`? What do the libraries really prove? | prototype P1 |
| X2 | A kernel-checked accepted run on a toy circuit | Is T8 feasible, and by which checking method? | prototype P2 |
| X3 | The LogUp core lemma with multiplied-out denominators | Is chapter D's algebra within Mathlib's reach? | prototype P3a |
| X4 | Root counting, grand product, vanishing lemmas as counts | Is the counting interface right? | prototype P3b |
| X5 | One refinement stage, plan-free and for any prime (the LogUp values, M5) | Route B's real cost | first task of S3 |
| X6 | Move the ArkLib pin on a branch and build the Reference | Does upstream's KZG extraction and Fiat-Shamir pay for the move? | half a day; before S5 and S7 |
| X7 | `batchErr` for three cut terms | Is there a proof, a counterexample at small size, or neither? | research; outcome recorded in SPEC §10.1 |
| X8 | The chain bookkeeping lemma for a two-round chain in VCVio | Is the lazy-oracle proof style workable? | first task of S7 |

### 7.3 Review points

- **RS1** (stops the work): you approve SPEC §5 (the relation, `KeyOf`, the bad sets' types) and
  decisions S1 to S13.
- **RS2**: the statement file is final, before the game layer's instance.
- **RS3**: the trust table and the gate.

## 7a. Roadmap to completion (2026-12-27)

Taken at 13:40 Paris from this worktree (`51397ee1` plus the merges of C8 and of B's glue), the
hand-off patches of `security-prototypes/_handoff/` and the agents' worktrees. Read, not built.
Task ids (`W7.x` for a worker, `O7.x` for the orchestrator) are those of DELEGATION.md Phase 7.
Sizes are lines of Lean, by judgement. "Unowned" means that no agent has the item and no chapter
assigns it; "not started" that a chapter names an owner layer and no agent is on it. `P1` to `P12`
are the statement changes proposed in §7a.6; the main session gives each its C-number when it
logs it.

While this section was being written the main session logged C13 to C16 (S23, S24) and merged
chapter F (`security/F-assembly.md`), the T2 chapter, layer F's two files, `Completeness/` and
layer I's `FullCore.lean`. They are taken into account: C13 is P6, C14 is the first half of P5,
C15 settles G6, C16 is P4. Chapter F §3 and §6 label the links of each chain (S0 to S9, G1 to G8,
A0, BC, EP, HR, H1); the table of §7a.2 gives the chapter's label where there is one, so the two
can be read side by side. Where this section departs from the chapter (G3, G4, P3) it says so.

**Finished means**: `Assembly/Headline.lean` proves every headline at `Layers.ofLayers`; the
package has no `sorry`; `tools/freeze.py check` passes; `Checks.lean` prints the axioms of each
headline; SPEC §12 holds a review by another model.

### 7a.1 Where each headline stands

| Headline | State | Missing |
|---|---|---|
| T1 `Refinement` | Left to right assembled (`Abstract/Refinement.lean:verify_refines_abs`) over 12 open lemmas, with layer A and four helpers. Right to left false as frozen; C12 accepted (S22), not applied. | The 12 lemmas; C12's definitions (P1); the converse (unowned); `inst.size < 2^31` (P3) |
| T2 `VerifierComplete` | Was false as frozen; corrected by C16 (S24). `Completeness/Defs.lean` written, `Completeness/Stages.lean` has 4 open stages. | The four stages, or the honest run accepted by the abstract verifier and the T1 converse (G10); a toy `Honest` instance |
| T3 `SoundCore`, T3′ `SoundCoreReference` | Layers B, C, D proved; E's algebra proved (`opening_core`, `residual_dichotomy`). No join. | The zero-safe twin of T1 (G2); `abs_sound` and its five links (G4); `BadChallenge`, `errPoly` and their counts (P5); `inst.size < 2^31` (P3) |
| T4, T4′ | `ks_bound` proved from three counts; `card_badHit_le`, `card_coll_le` proved in layer G's worktree; `ks_count` open. | The Reference instance of `ChainProtocol` and `Laws` (not started); six fields of `Layers`; `abs_sound` |
| T5 | Proved: `Assembly/T5.lean:t5`. | Nothing |
| T6 | `ivc_depth_bounded` proved; `eval_fromDualMsm` proved in layer H's worktree; `Assembly/Ivc.lean:ivcDepthBounded_of_ivc` proved. | P9 (the frozen T6 is a placeholder); the merge of layer H |
| T7 `ContractSoundCore` | `Assembly/Layers.lean:contractSoundCore_of_soundCore` proved. | T3; the step from the generated contract (unowned, G9) |
| T8 | `Witness/FullCore.lean:jointWitness` proved; `KnownSecretForgery` open. | `ChallengeFree fullCircuit`, no witness for the false instance; a key family for T4's hypothesis (G13) |
| T9 | `Code/KeyCheck.lean:keyCheck_sound` proved in worktree. | `KeyCheckAccepts` on the deployed circuits: needs you (G11) |
| T10 `NoPanic` | Refuted as frozen: `Code/Refute.lean:not_noPanic`. `Code/Trace.lean` proved, `Code/FirstHalf.lean` has one open lemma. | P7; the walk of the second half |
| T11 | `Code/Canonical.lean:canonicalProof` proved in worktree, given `L.schedule = pointSchedule`. | One definition of the schedule with layer F; the merge |
| T12 | The frozen statement is vacuous (every hash has a collision). The intended statement, `Code/InputsBound.lean:inputsBound_queries`, is proved in worktree. | P8; the merge |

Also done in a worktree and waiting for a merge: the falsifiers of rule V3
(`Falsifiers/{Selectors,Lookup,Cosets,InstSize}.lean`, no `sorry`).

### 7a.2 The critical path

T5, T6, T8, T9 (first half), T11 and T12 need decisions and merges, not proofs. The path that
decides the date is the one to T4:

```
P1 defs (W7.A1) ──┬─► rows M8, M9 (W7.A6, W7.A7) ◄── grouping (W7.E1)
chain (W7.A2) ────┤
run cut (W7.A3) ──┼─► T1 left to right, both partials (W7.A9) ─► T1 converse (W7.A8) ─► T1, T2 (W7.T2)
rows M2-M7 (A4,A5)┘                     │
                                        ▼
bad sets (W7.S1) ──┐
opening (W7.S2) ───┤
explained (W7.S3) ─┼─► abs_sound (W7.S6) ─► T3, T3′, T7 (W7.F2)
adapters (W7.S4) ──┤         │
identities (W7.S5)─┘         ▼
ks_count (W7.G1) ──► Reference Laws (W7.G2) ─► T4, T4′ (W7.G3) ─► Headline, Checks, gate (O7.Z1) ─► review (O7.Z2)
```

The design choice behind the graph (see G3, G4): soundness is proved once, on the abstract
verifier and for arbitrary challenges (`abs_sound`). T3 is then T1 left to right followed by
`abs_sound`; layer G's `Laws.core` is `abs_sound` itself. With C12 the abstract rows carry the
point sets and the interpolants, so E's `opening_core` applies to them directly and the run-level
`phases_spec` is needed only inside T1.

| Id | Deliverable (file: declaration) | State | Size | Waits for |
|---|---|---|---|---|
| W7.A1 | `Abstract/Formulas.lean`: `claimsOf`, `setsOf`, `interp`; `Abstract/Accepts.lean`: rows M8, M9a, M9c in the form P1 | open, layer A (chapter F: O3.2) | 250, and guards on the 8 toy runs | nothing |
| W7.A2 | `Abstract/Chain.lean`: `challenge_eq`, `verify_congr_of_queries`; `Abstract/RunChain.lean`: `run_reads`, `challenge_eq_open` | open, layer A | 700 to 1,000 | nothing |
| W7.A3 | `Abstract/Run.lean`: `runOk_of_verifyMsgs`, `ids_of_linearize`, stated over the `partials` of `verifyVia` | open, helper; the restatement not started (chapter F: S1, layer A) | 300 | nothing |
| W7.A4 | `Abstract/RowLagrange.lean:lagrangeTriple_eq`; `Abstract/RowNamed.lean:algebraOf_named` | open, helper | 300 | nothing |
| W7.A5 | `Abstract/RowIdentities.lean:identities_eq`, for both partials, as an equality of options | open, helper (one direction, one partial today) | 700 to 1,000 | W7.A4 |
| W7.A6 | `Abstract/RowLinearize.lean`: `queries_row`, `linLast_row` in the form P1; new `linearize_labelsCover` | open, helper; the new lemma unowned | 400 | W7.A1 |
| W7.E1 | `Opening/Code/Grouping.lean:grouping_sound`, the last open code lemma (`buildQ_sound`, `fEval_sound`, `finalCom_sound`, `vCalc_sound`, `lagrangeInterpolate_sound` are proved, in two worktrees) | open, layer E | 400 to 600 | W7.A1 (the target formula) |
| W7.A7 | `Abstract/RowOpening.lean:opening_rows` in the form P1, from E's code lemmas; `Abstract/RowPairing.lean:pairing_row` | open, helpers | 400 | W7.A1, W7.E1 |
| W7.A9 | `Abstract/Refinement.lean`: `verify_refines_abs`, new `verifyZS_refines_absZS` | assembled; the twin not started (S1) | 150 | W7.A2 to W7.A7 |
| W7.A8 | `Abstract/Converse.lean:abs_refines_verify` (layer F's `AbsRefinesVerify`) | not started (chapter F: O3.2, layer A) | 800 to 1,200; 400 if the rows are equalities | W7.A1 to W7.A7 |
| W7.S1 | `Assembly/Bad.lean`: the bad set of each round, `BadChallenge`, `errPoly`, `badSets_small` (P5) | not started (chapter F: BC, EP, G6; layer F) | 500 | P5 |
| W7.S2 | `Opening/Abs.lean:opening_abs`: `opening_core` and `residual_dichotomy` at the grouping of `V.sets` | unowned (replaces the run-level route of chapter F's S3: G3) | 400 | W7.A1 |
| W7.S3 | `Assembly/Explained.lean:explained_of_reps`: `ExplainedQueries` of `claimsOf` from `Reps`, `KeyOf.fixed`, `KeyOf.sigma` and the polynomial of the linearisation commitment | unowned | 400 to 500 | W7.A1 |
| W7.S4 | `Piop/Permutation/Adapter.lean`: Core's `PermutationOk` to layer C's hypotheses, `frDelta_labelsOk`, `exists_polys_of_rows`; `Piop/Logup/Rows.lean`: the row reading of `lookupPolys` | not started (chapter F: S5a layer F, S6a layer D) | 500 | nothing |
| W7.S5 | `Assembly/Identities.lean:identities_abs`: from `Formulas.identitiesOf` and true evaluations to the hypotheses of B's quotient theorem (`hlin`, `hcheck` of chapter F's S4) and of C's and D's | unowned | 700 to 1,000 | W7.A5, W7.S4 |
| W7.S6 | `Assembly/AbsSound.lean:abs_sound`; `Assembly/T3.lean`: `soundCore`, `soundCoreReference`, `contractSoundCore` | not started (chapter F: S7 to S9, layer F; `abs_sound` itself unowned) | 500 to 700 | W7.S1 to W7.S5, W7.A9 |
| W7.F2 | `Assembly/Contract.lean:contract_sound`: the main package's `SoundDespiteFailuresZeroSafe`, then `contractSoundCore` | unowned | 200 | W7.S6 |
| W7.G1 | `Game/Experiment.lean:ks_count` (C11's form); merge of `Game/Bytes.lean`, `Game/TableCount.lean`, `card_badHit_le`, `card_coll_le` | open, layer G | 300 left | nothing |
| W7.G2 (a, b) | `Assembly/Game.lean`: `refProtocol : ChainProtocol` with the chain's laws (a); the soundness laws and `refLaws : Laws` (b) | not started (chapter F: G1 to G7; layers G, F) | 800 to 1,200 | W7.S1, W7.S6 (`core`), W7.A2 |
| W7.G3 | `Assembly/Layers.lean`: `Prover`, `ksExperiment`, `rootAdvantage`, `rounds`, `roundError`, `chainError`; `Assembly/T4.lean`: `knowledgeSound`, `knowledgeSoundPlain` | not started (chapter F §2.5, G8) | 500 to 700 | W7.G1, W7.G2 |
| W7.T2 | `Completeness/Stages.lean:honestAccepted` on the abstract side; `Assembly/T2.lean:verifierComplete`; a toy `Honest` instance | open, T2 agent (chapter F: HR) | 600 to 900 | W7.A8 |
| W7.H1 | T6: `Statements.IvcDepthBounded` in the form of `ivcDepthBounded_of_ivc` (P9); merge of `eval_fromDualMsm` | proved | 100 | P9 |
| W7.I1 | T8: `Witness/FullCore.lean:knownSecretForgery`; a key family `∀ τ, KeyOf …` on the toy circuit; the nine links of `Witness/FullLit.lean` removed (P12) | open, layer I | 300 | nothing |
| W7.C1 | T9: merge of `keyCheck_sound`; `keyCheck` evaluated on the toy keys; chapter K | proved in worktree | 100 | nothing |
| W7.C2 | T10: `KeyShape` with the planner's conditions (P7); `Code/FirstHalf.lean:firstHalf_safe`; `Code/NoPanic.lean:noPanic` | open, T10 agent | 1,500 to 2,500 | P7 |
| W7.C3 | T11: `canonicalProof` at `Layers.ofLayers` | proved in worktree | 50 | nothing |
| W7.C4 | T12: `Statements.InputsBound` in the form of `inputsBound_queries` (P8) | proved in worktree | 50 | P8 |
| O7.Z1 | `Assembly/Headline.lean`, `Checks.lean`, the gate script; chapters F, J, K, L; SPEC §9, §10, §12 | not started | 400 | everything above |
| O7.Z2 | The review of DELEGATION Phase 5, by another model | not started | | O7.Z1 |

The longest single items are W7.A5 (the identity values, with LogUp's chunks), W7.E1 with W7.A7
(the grouping is a sort and a deduplication to be proved equal to a formula), W7.S5 and W7.G2.
W7.S1 to W7.S5 depend on definitions only, so they start now, beside layer A's rows.

### 7a.3 Waves

The machine carries about fifteen agents that build Lean. Each wave stays under that.

| Wave | Starts | Work | Agents |
|---|---|---|---|
| 7.0 | now; 1 to 2 hours | The main session logs or vetoes the proposals still open (P1's text, P2, P3, the second half of P5, P7 to P12) and finishes merging the finished worktrees (O7.0, order in DELEGATION Phase 7). Layer A applies W7.A1. | main session, layer A, 1 for the merges |
| 7.1 | now | W7.A2 to W7.A7 and W7.E1 with the agents already on them (A, four helpers, E, two helpers). W7.S1 (layer F's agent, who owns `Layers`), W7.S3 (the T9 agent, free), W7.S4 (the agents of layers C and D, resumed), W7.S5 (layer B's agent, resumed), W7.G1 (G and its helper), W7.C2 (the T10 agent) | 15 |
| 7.2 | as each input lands | W7.S2 (layer E, after W7.E1); W7.A9; W7.A8 (two agents, by row); W7.S6; W7.G2 (two agents: the chain laws, with the T11/T12 agent, who has `chainQueries_inj`; the soundness laws, with layer G); W7.T2; one agent for W7.H1, W7.I1, W7.C1, W7.C3, W7.C4 | 8 to 10 |
| 7.3 | after W7.S6 and W7.G2 | W7.G3, W7.F2, O7.Z1 | 3 |
| 7.4 | after O7.Z1 | O7.Z2, and the fixes it asks for | 1 reviewer, 2 to 4 workers |

Witness modules need 6 to 14.5 GB each and are built one at a time; nothing on the critical path
imports them.

### 7a.4 When

By judgement, from one day of measured pace (wave 1 closed 102 declarations in about half a day
with thirteen agents) and about 13,000 to 17,000 lines left:

| Milestone | Earliest | Likely | Latest |
|---|---|---|---|
| T5, T6, T8, T9 first half, T11, T12 at `Layers.ofLayers` | 2026-12-27 evening | 2026-12-28 | 2026-12-29 |
| T1 left to right, both partials | 2026-12-28 morning | 2026-12-28 evening | 2026-12-30 |
| T3, T3′, T7 | 2026-12-28 evening | 2026-12-29 | 2026-12-31 |
| T1 converse, T2, T10 | 2026-12-29 | 2026-12-30 | 2027-01-01 |
| T4, T4′ | 2026-12-29 evening | 2026-12-30 | 2027-01-02 |
| Headline file, no `sorry`, gate | 2026-12-30 | 2026-12-31 | 2027-01-03 |
| Review held and its fixes merged | 2026-12-31 | 2027-01-02 | 2027-01-05 |

What could stretch it:

- **More false statements.** Sixteen were logged on 2026-12-27 alone (C1 to C16), and three more
  wait (T6's placeholder, T10, T12). Each costs one to three hours and a re-proof downstream. The
  join W7.S6 is where the next ones will show: it is the first time the layers meet.
- **The grouping** (W7.E1, W7.A7): `constructIntermediateSets` and `buildQ`'s sort against a
  formula. If the equality costs more than a day, state `setsOf` as "a list with these
  properties" (points, members, order) instead of a function; the converse then needs
  uniqueness, which the sort gives.
- **The identity values** (W7.A5) in both directions, with LogUp's chunking.
- **`Laws.block_inj`** as layer G states it quantifies over every message at every round and
  over statements of any size; the Reference's blocks are injective on scheduled messages only.
  A shape predicate in `ChainProtocol` may be needed (a change inside layer G).
- **Merges**: about ten worktrees still hold unmerged work, two of them the same six files of
  `Opening/Code/`. Drift grows by the hour.
- **Safeguards** stopping an agent on a soundness brief (standing rule: relay, do not reword).
- Not counted in the dates: the second half of T9 (your data), a proof of `IvcCircuitSpec` for a
  real recursion circuit (out of scope by U5), a VCVio restatement of T4 (G12).

### 7a.5 Gaps and proposed fixes

Each gap says how it was found and what to do. G1 to G5 are on the critical path.

**G1. C12 has no text yet, and the helpers are proving the old rows.** Found by reading
statement-changes §C12 against the helpers' files (`RowLinearize.lean`, `RowOpening.lean`): C12 is
to be applied "after the helpers land", and `opening_rows` still ends in `∃ rs`. Fix: apply the
text P1 now (W7.A1), before more proof is written on the old form; restate `queries_row`,
`linLast_row`, `opening_rows` on it. Check first, by `#guard` on the 8 toy runs, that `setsOf` and
`interp` return what `constructIntermediateSets` and `buildQ` compute, and that `msgsBadEval` no
longer satisfies the abstract verifier.

**G2. T3 and T7 are stated on the zero-safe run; T1 refines `verify` only.** Found by searching
layer A for `verifyVia` and `zeroSafePartials`: no lemma mentions them, and `Abs.AcceptsZS` has
no theorem that concludes it from a run. Layer F's `verifyVia_zeroSafe_of_verify` goes the other
way. Chapter F §3.3 lists the link (S1) and gives it to layer A; no agent has it. Fix: state `runOk_of_verifyMsgs`, `ids_of_linearize` and `identities_eq` over the `partials`
argument (W7.A3, W7.A5) and add `verifyZS_refines_absZS` (W7.A9). Cheap today, a second walk of
the run later.

**G3. Two walks of the opening code.** Found by comparing `Opening/Guard.lean:phases_spec` (cut
into E's five code lemmas, on the run's records) with layer A's `opening_rows` (the same three
phases). Chapter F's S3 takes the run-level route, which also needs `Grouped.ofRun`, not yet
defined. Fix: one walk. E's code lemmas become the proof of `opening_rows` in the form P1.
Soundness of the opening is then drawn from the abstract rows (W7.S2), where `Grouped` is read
off `V.sets`; `phases_spec`, `DescribesRun` and the run-level `opening_sound` are removed or kept
as corollaries (P11). C10's `LabelsCover` is then discharged once, inside `opening_rows`. It can
be: `computeLinearizationCommitment` adds one point, one scalar and one label at each step (found
by reading `Reference/Exec/Linearization.lean`), so the labels of the linearisation query cover
its points; every other query is one piece. The lemma is new, about 60 lines, in the style of B's
`foldlM_newLinear_ok` (W7.A6: `linearize_labelsCover`).

**G4. No agent is on the join, and one of its links does not close.** Found by reading chapter F
§3.3 and §3.4 against `Game/Protocol.lean`. The chapter lists the links (S2 to S9, G1 to G8) and
names owner layers; no agent has any of them. Its link G4 takes `Laws.core` from T3. But T3
speaks of the challenges that a hash gives, and `Laws.core` of any list of challenges. So the
proof has to pass through a statement on the abstract verifier at arbitrary challenges:
`abs_sound` (W7.S6), from `Abs.AcceptsZS` to `Outcome`. T3 is then S1 followed by `abs_sound`,
and `Laws.core` is `abs_sound`. Its inputs: the bridge from A's formulas to B's, C's and D's
hypotheses (W7.S5); `ExplainedQueries` from the coefficients and the key (W7.S3, in no chapter);
Core's `PermutationOk` to layer C's, and the row reading of `lookupPolys` (W7.S4); the opening on
the abstract rows (W7.S2). Then the Reference instance of `ChainProtocol` and `Laws` (W7.G2) and
the six game fields (W7.G3). Fix: assign them now (wave 7.1); they wait for definitions, not for
proofs.

**G5. `BadChallenge` is one free proposition and nothing bounds it.** Found by comparing SPEC
§7.3, which has `Statements.BadSetsSmall`, with the compiled `Statements.lean`, which does not.
`Layers.BadChallenge` takes `τ` and the coefficients and is not indexed by round; T3 at a layer
record with `BadChallenge := True` is trivially true (rule V13 covers the root disjunct only).
C14 gave `BadChallenge` the environment; it did not give it rounds or a count. Fix (P5):
`ChainProtocol.bad` already has the right type (round, the messages, explanations and challenges
before it; no `τ`). Define `Layers.BadChallenge` as "some round `j` has `ch[j]` in
`refProtocol.bad j` of its prefix", and state the headline `BadSetsSmall` as `refLaws.bad_count`
with the numbers of SPEC §6.3. It costs no extra proof: the game needs both (W7.S1). The set
for `x3` is on the 128-bit cut value; E's `bad3` is on the raw one: one lemma with
`card_truncate_fibre_le` links them.

**G6. `extract` reads advice column `c` from message `c`.** Found by reading `Core/Key.lean`
(marked CRUDE) against `Reference/Exec/Verifier.lean`: the verifier reads advice commitments
phase by phase and places them by column (`scatterIndexed`); `KeyShape` has no
`advicePhaseColumnOrder`. For a key whose phases are not in column order the extracted table has
its columns permuted, and T3 is false. Layer F found the same (chapter F §4.2). Decided while
this was written: C15 (S23), `extract` by the schedule's position, applied by the Core agent.
What remains: B's `extractEnv` and `interpolates_extractEnv_of_keyOf`, and layer I's
`full_satisfied`, are checked again on the new `extract` (inside W7.S5 and W7.I1).

**G7. Hypotheses that the assembly cannot discharge.**
- *T1 and T3, `inst.size < 2^31`.* The frozen T1 has no such hypothesis and layer A's theorem
  needs it. Layer F put it inside `absAccepts`, which needs the fact `WideInputsRejected`
  (chapter F: A0), and its zero-safe twin for T3 (S0: `inst.size ≤ C.n` does not give the bound
  when `k ≥ 31`). Both are unproved, and by research 15 §2.2 the panic they rest on
  (`verifier.rs:370`) is reached only by a key that queries the public-input column: for another
  key the fact is doubtful. Fix (P3), departing from the chapter: a hypothesis of T1 and T3. It
  excludes 64 GiB of calldata; A0 and S0 are then not needed.
- *T10, `KeyOf`.* Refuted (`not_noPanic`): `KeyOf` lacks the planner's checks. Fix: P7.
- *T6, well-sizedness (C5).* Not discharged: `WellSized` and `NamesIn` of the proof's
  accumulator are a field of `StepRel` (`pa_sized`), so they sit inside the named hypothesis
  `IvcCircuitSpec.sound`. Acceptable under U5, since a circuit fixes these lengths by its
  layout; say it in T6's reading and in §9.
- *T6, `2^224 ≤ p`.* No instance at the toy prime. Rule V1 for T6 is the ideal-relation
  `example` of `Accumulator/Ivc.lean` at an abstract prime; say so in SPEC §10.
- *T6, the fold bound.* Chapter F's link H1 (`foldBound` from the circuit and T5) is the
  random-oracle heuristic inside the circuit. Under U5 and S10 it stays a hypothesis of T6; do
  not schedule H1.
- *T4, `∀ τ, KeyOf C F τ N (vkOf τ)`.* Layer I has `full_keyOf` at one `τ`. Rule V1 needs the
  family (W7.I1): the shape fields do not read `τ`, the commitments are `commit τ` by definition.
- *C10, `LabelsCover`.* Dischargeable: G3.

**G8. Statements that are false or vacuous as frozen, beyond C1 to C12.**
- *T2* was false: the honest data could not see `F`. Corrected by C16.
- *T6* is a placeholder: its event and its two predicates are parameters. Fix: P9.
- *T10* is false: P7. *T12* is vacuous: P8.
- *T4* says what `Layers.ofLayers` puts in `ksExperiment`, `Prover` and `rootAdvantage`, and no
  more. C13 gave `rootAdvantage` the key family. The reading of these three definitions is the
  first item of the review (O7.Z2).
- *`Statements.All`* puts the universal headlines and the existential T8 under one prime and one
  group. At the toy group it is provable (layer F's `all_of_parts`) and says nothing about
  BLS12-381; at any other it is not provable. Fix: P10.
- *T7* as compiled starts from `ZeroSafe.Accepts`, not from the contract: G9.

**G9. T7 stops one step short of the contract.** Found by comparing SPEC §7.6's sketch (generator,
linked contract, exclusion A3) with the compiled `ContractSoundCore` and chapter F §3.7, which
ends at `ZeroSafe.Accepts`. Fix: W7.F2, a theorem in
`Assembly/Contract.lean` that composes the main package's `SoundDespiteFailuresZeroSafe` with
`contractSoundCore`. To check there: when the key carries an accumulator, which statement says
what the contract's accumulator check buys (T5 on the accumulator read from the inputs).

**G10. T1's converse and T2 share one need.** Each row of the abstract verifier should be proved
as an equality between the Reference's result and the formula, not as an implication. Then the
converse (W7.A8) is a rewrite per row, T2 is "the honest messages satisfy the formulas" plus the
converse (layer F's `verifierComplete_of_refinement`), and the T2 agent's Reference-side stages
are not a third walk of the verifier. Fix: say it in the helpers' briefs now; move the T2 agent
to the abstract side (W7.T2).

**G11. The second half of T9 needs you.** `KeyCheckAccepts` on the deployed circuits needs their
fixed columns and permutation, which the key does not carry (DELEGATION O6.2). It is the only item
with an outside dependency; nothing else waits for it. Fix: decide whether to export the data from
key generation (no generator change) or to leave T9 at its first half and say so in §9.

**G12. Deviation from U8 to log.** T4 is proved as a count over lazy tables, not in VCVio's
probability monad (the fallback of §8, taken by layer G). A VCVio restatement is 500 to 800 lines
and proves nothing new. Fix: log the counting form as the delivered T4 and the restatement as
optional follow-up. The numeric value of the bound on the deployed profile (rule V11) and the
`batchErr` caveat (trial X7) have no owner: one `example` in `Assembly/Bound.lean`, after W7.G3.

**G13. Coverage against SPEC §9 and §8.**
- §9.2, columns "Sound" and "Complete": every row has a layer lemma, and no row has its use in T3
  or T2 yet (G4). Row "Accumulator check": covered by T5, not linked to T7 (G9).
- §8, rule V3: done in worktree; `Code/Refute.lean`'s key becomes the falsifier of P7's
  conditions.
- §8, rule V1 for T2 (a toy `Honest` instance), for T4 (G7) and for T6 (G7).
- The nine `sorry` of `Witness/FullLit.lean` are in no headline's closure (T8 is existential, and
  `jointWitness` does not use them). Fix: remove them (P12), so that the package can reach zero.
- Chapters cited by Lean files and not in `docs/security/`: `J-code.md` (in the T10 agent's
  worktree), `K-keycheck.md` (T9) and `L-encoding.md` (T12), found in no worktree;
  `V3-falsifiers.md` waits for its merge. Fix: O7.Z1.
- SPEC §12 (the review) is empty; `Headline.lean`, `Checks.lean` and the gate (phase S9) are not
  started. Fix: O7.Z1, O7.Z2.

**G14. Merge debt.** Found by listing the agents' worktrees: finished work sat in fourteen of
them at 13:30 (falsifiers, T8, `eval_fromDualMsm`, T9, T11, T12, layer F's links, G's counts, E's
code lemmas twice); the main session has merged F, T2 and I since. Fix: finish O7.0 today, in the order of DELEGATION Phase 7; from then on a worktree is
merged when its task closes, not at the end of a wave.

### 7a.6 Texts of the proposed statement changes

**P1 (the text of C12).** In `Abstract/Accepts.lean`, structure `Abs.AcceptsZS`, the fields
`queries`, `linLast`, `grouped` and `fEval` are replaced by three:

```lean
  /-- M8: the claims are the formula's: one per entry of `queryShape`, its point the rotation of
      `x`, its commitment the slot's, its value the evaluation of that name; the last one is the
      linearisation. -/
  queries : Formulas.claimsOf vk F ch.x pr V.linCom V.linEval = some V.queries
  /-- M9a: the point sets are the grouping of the claims by commitment slot. -/
  grouped : Formulas.setsOf ((queryShape vk F).map (·.1)) V.queries = some V.sets
  /-- M9c: `f` at `x3`, with the interpolant of each set's `x1`-batched values. -/
  fEval : V.fEval = ((List.range V.sets.length).map fun i =>
      let S := V.sets.getD i ([], [])
      ch.x2 ^ i * (pr.qEvals.getD i 0 -
          (Formulas.interp (weights E F ch.x1 S.2.length) S).eval ch.x3) /
        ((S.1.map fun s => ch.x3 - s).prod)).sum
```

`x3Fresh`, `finalCom`, `v` and `pairing` are unchanged. The three formulas go in
`Abstract/Formulas.lean` and call nothing of the Reference on proof data (rule V4):
- `claimsOf vk F x pr linCom linEval : Option (List (Fr p × G₁ × Fr p))` walks `queryShape vk F`.
  Entry `(some slot, rot)` gives `(vk.domain.rotateOmega x rot, the commitment of slot, the
  evaluation of that name in splitEvals vk F pr.evals)`: a parsed point of `pr.coms` for an advice,
  permutation, lookup or trash slot, the key's commitment for a fixed or sigma slot, the identity
  for the committed instance. Entry `(none, .cur)` gives `(x, linCom, linEval)`. `none` if a slot
  has no commitment (the failure sites that only a key can reach).
- `setsOf slots claims : Option (List (List (Fr p) × List (G₁ × List (Fr p))))` is
  `constructIntermediateSets` on slots: the distinct points in order of first appearance, for
  each slot its list of point indices, one set per distinct sorted index list, in the order
  `buildQ` leaves them; in a set, the members in `buildQ`'s order, each with its values in the
  order of the set's points. `none` on a repeated (slot, point) (D18).
- `interp ws S : (Fr p)[X]` is the Lagrange interpolant on the points `S.1` of
  `z_j ↦ Σ_k ws[k] · (S.2[k]).2[j]`.

Affects T1 (both directions) and, through `Layers.ofLayers`, T2, T3, T4 and T7. A strengthening
of the abstract verifier: no proof that used the old rows as hypotheses breaks, since the old
`queries`, `linLast` and `grouped` follow from the new ones.

**P2 (inside layer A, under S18).** `runOk_of_verifyMsgs`, `ids_of_linearize`, `identities_eq`
take the `partials` of `verifyVia`; new `verifyZS_refines_absZS`.

**P3.** `Statements.Refinement`, `Statements.SoundCore` and `Statements.SoundCoreReference` gain
the hypothesis `inst.size < 2 ^ 31`; layer F's `absAccepts` drops its conjunct and
`WideInputsRejected` is deleted. `Statements.ContractSoundCore` takes `ni < 2 ^ 31` as well,
unless `ZeroSafe.Accepts` already bounds `ni` (to check when applying).

**P4.** Logged as C16 (S24) while this was written: `Layers.IdentitiesHold` and
`Layers.NoFailurePoint` take `E`, `F` and `vk`; `Statements.VerifierComplete` gains
`inst.size < 2 ^ 31`.

**P5.** First half logged as C14 (S23): `BadChallenge`, `errPoly` and `Outcome` take the
environment. Second half, open: `Layers` gains `badSet` (the round, the messages and challenges
before it, the coefficients' polynomials; no `τ`) and `roundDegree`; `Layers.BadChallenge` is
`∃ j, ch[j] ∈ badSet j (the prefix of j)`; new headline `Statements.BadSetsSmall`:
`AtMost (L.badSet … j …) (L.roundDegree … j)` for every round `j` and every prefix, with the
numbers of SPEC §6.3. `Layers.ofLayers` fills `badSet` with `refProtocol.bad`.

**P6.** Logged as C13 (S23) while this was written: `Layers.rootAdvantage` takes `vkOf`, `E`
and `F`.

**P7.** Core's `KeyShape` gains the planner's conditions that research 15 §5 lists (advice and
fixed queries in range, a fixed commitment for every fixed column, the permutation's columns
queried, every expression's queries readable). T10 keeps `KeyOf` and gains `inst.size < 2 ^ 31`.
`gate_keyOf` and `full_keyOf` are proved again; the key of `Code/Refute.lean` becomes the
falsifier of the new conditions.

**P8.** `Statements.InputsBound`: the collision disjunct becomes "two of the chain's own hash
inputs collide"; the equal-size hypothesis goes; the conclusion is `ms.dropLast` (the last
message enters no hash input). This is `inputsBound_queries`.

**P9.** `Statements.IvcDepthBounded` becomes the statement of `ivcDepthBounded_of_ivc` with its
event `IvcFails`, `foldBound` and `levelSound` unfolded, and the hypotheses `IvcCircuitSpec`,
`IvcEncodingOk`, `2 ^ 224 ≤ p`, `p < 2 ^ 256`, `1 ≤ d` and the chain condition named.

**P10.** `Statements.All` is removed. `Assembly/Headline.lean` lists each headline with its own
binders: the universal ones for every prime and every admissible pairing, T8 at the toy group.

**P11.** `Opening/Guard.lean`: `phases_spec`, `DescribesRun` and the run-level `opening_sound`
are removed once `opening_rows` (P1 form) and `opening_abs` are proved. C10 lapses with them.

**P12.** `Witness/FullLit.lean`: the nine link lemmas are removed.

## 8. Risks

| Risk | Sign | Response |
|---|---|---|
| The relation or `KeyOf` is wrong | a falsifier fails, or T8's toy key does not satisfy `KeyOf` | S2 runs before any soundness proof; RS1 |
| A statement is vacuous | a hypothesis set with no instance | V1 to V12; the review of SPEC §12 |
| `batchErr` cannot be bounded for three or more cut terms | X7 finds nothing | The theorems stand; the deployed profile's number stays conditional; say so. The untruncated profile is unaffected. |
| `SelectorsLinear` fails on a deployed circuit | the decidable check returns false | A finding of high severity for the circuit, not for this track. Report it; T3 does not apply to that key. |
| Refinement costs more than estimated | X5 exceeds twice its estimate | Fall back to route A (reuse the generator-tied theorems at the BLS prime) for that stage |
| The kernel cannot evaluate `verify` on the toy run | X2 fails by every method | Prove acceptance through T1 and T2 on the toy instance instead of by evaluation |
| VCVio's oracle machinery does not fit the chain lemma | X8 fails | State and prove the chain lemma as a counting statement over finite oracle tables |
| ArkLib lemmas used have `sorry` in their closure | `Checks.lean` shows `sorryAx` | Prove locally from Mathlib; the per-argument lemmas do not need ArkLib |
| The pin moves under us | upstream deletes an API | S9; the track depends on few library modules, listed in `Checks.lean` |
| A sub-agent is stopped by a model's safeguards | the agent returns a block message | Relay it to you; do not redo or reword (standing rule) |

## 9. What stays trusted at the end

SPEC §4.2. In one line: the algebraic group model, the random-oracle model for Keccak-256, the
hardness of the root game on BLS12-381, the setup ceremony, the port audit, `KeyOf` for the
deployed key, the value of `batchErr` beyond two terms, and T6's hypotheses.
