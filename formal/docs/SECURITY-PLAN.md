# Security of the Reference verifier: plan

Status: draft for review. Base: `41295e8a`. What is to be proved is in
[SECURITY-SPEC.md](SECURITY-SPEC.md); this document says in what order, by which technique, at
what cost, and what can go wrong. It follows the layout of [PLAN.md](PLAN.md).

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
