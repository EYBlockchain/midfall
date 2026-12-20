# A certified compiler for the Midnight Halo2 verifier

Design review and implementation plan for `formal/baseline` at
`e4a2f045556218f24848a935c125a9a2f1d714df`. This is a proposal. The branch does
**not** yet prove equivalence to a generated Solidity contract.

**Keep the Lean port. Repair the boundary of the proof.** There is a useful
generator, verifier, operational semantics and block proof framework here.

**Finish at the exact Solidity sources, including the embedded Yul.**
Prove correctness for every checked build and prove successful compilation
for every input in the advertised domain. Keep `verifyNative` fixed.
If the algorithms disagree, repair both the Lean 4
and Rust emitters and recheck their exact sources. Compilation by `solc`, EVM bytecode,
deployment and gas costs are outside the release.

**Certify two quotient modes for the base and IVC profiles.** Retain QVM as
the default and support the Direct lowering from `quotient-hybrid` as a
first-class choice. Rust already contains both. Lean's current `ValidV3`
logically excludes Direct. Add an indexed validity theorem and share the
proof of everything that depends only on their common interface.

**Include [PLAN-V3 M9](plans/PLAN-V3.md#L999) in the release.** Prove
the IVC decider for a carried point-and-scalar accumulator, including
the external pinned QVM evaluator and inline Direct path. Use the
[Lean batched reference](certified-compiler/IVC.md#2-exact-equivalence-claim)
for accumulator builds and recover the unmodified `verifyNative` claim
when there is no accumulator. Distinguish exact equivalence to the
batched check from agreement with the two separate Rust checks, which
has the single possible cancellation value described in M9.

**Require matching Rust and Lean sources.** For identical inputs, QVM
must match QVM and Direct must match Direct at the same placement.
Compare the verifier, verifying key and any external evaluator, including
every Solidity and Yul token. Allow
only comments and formatting to differ. The Rust generator must incorporate
the same point checks, domain-root handling and lookup guards as Lean.
The Lean generator must reproduce Rust's selected Direct optimizations.

- [Operational plan](certified-compiler/EXECUTION.md) and [live evidence](certified-compiler/PROGRESS.md) track implementation beyond this baseline.
- [Mandatory coverage, kernel-checked witnesses and pairing evidence](certified-compiler/EXECUTION.md#coverage-and-closed-witnesses) and the [independent audit](certified-compiler/EXECUTION.md#independent-release-audit) apply across the base and IVC profiles.
- [Specification and release claims](certified-compiler/SPEC.md) defines what “equivalent” means.
- [Rust and Lean source parity](certified-compiler/SPEC.md#10-rust-and-lean-source-parity) defines the comparison and [P0–P4](certified-compiler/EXECUTION.md#rust-and-lean-parity-work) specify the repairs, proofs and release checks.
- [Execution plan and proof automation](certified-compiler/EXECUTION.md#proof-automation) gives the order of work and the tests for reusable proofs.
- [QVM and Direct implementation and proof plan](certified-compiler/QUOTIENTS.md) specifies both paths and the common quotient theorem.
- [M9 IVC proof and tests](certified-compiler/IVC.md) defines the widened profile, theorem, evaluator and F2 release evidence.
- [Checked prototype, fixture replay and reproducible measurements](certified-compiler/README.md) separates proofs from experiments.
- [Earlier backend experiments](certified-compiler/BACKENDS.md) are optional background outside the source release.
- [Schedule and two-week calibration](#how-long-with-ai) gives cumulative estimates and the first experiments to run.

## What would convince us?

For **every** successful checked generation, the theorem covers the
exact UTF-8 files `Halo2Verifier.sol` and `Halo2VerifyingKey.sol`, plus
`Halo2QuotientEvaluator.sol` for pinned external evaluation. For
every compressed proof and correctly shaped public input, the pinned
Lean verifier accepts iff the encoder produces a call that the source
semantics executes successfully, returning precisely ABI `true`.
Every in-scope raw `verifyProof` call must terminate. A successful call
must correspond to an accepted native proof, even when the caller
bypasses our encoder. Rejection must leave no committed effects.

| Milestone | Evidence |
|---|---|
| Checked generation | All files, their mode, placement and key data are bound to one successful generator run. |
| Compilation coverage | A generic theorem derives successful generation and receipt validation from the frozen input conditions for every [required build](certified-compiler/IVC.md#1-supported-builds). |
| Kernel-checked non-vacuity | Closed Lean proofs exhibit final generation, initialization, one accepting and one rejecting call on the same build for every target. |
| Production pairing | Bind the exact setup query, prove the model and transfer results, and identify any remaining [production assumptions](certified-compiler/SPEC.md#production-pairing-boundary). |
| Yul body | The selected quotient path and all shared blocks implement the same verifier in the modeled call environment. |
| Source parity | Independent Rust and Lean outputs match in each mode. A verified checker transfers source behavior to the exact Rust files. |
| M9 IVC | The widened theorem covers the accumulator, evaluator and batched result. The F2 decider passes the [required gates](certified-compiler/IVC.md#4-m9-release-gate). |
| **Final source release** | Both generators' parsed Solidity files, their constructors, public interface and embedded Yul jointly satisfy the [source theorem](certified-compiler/SPEC.md#4-source-execution-and-equivalence) for QVM and Direct. |

The result is generic over supported circuits. A downstream user trusts
`solc` and the execution environment when using compiled contracts.
Compiler output and chain execution are unnecessary to check the source
certificate.

## How the proof works

Prove a theorem about a **checker** once. Each time we generate a verifier
we give that checker the original input, the selected quotient mode, the
complete source bundle and evidence relating its files. AI, Rust, Lean code
generation and solvers can propose evidence. Lean must check it against
the input and those exact files. The certificate then covers all proof
inputs, including calls made without our encoder.

1. **Meet at the same messages.** The native verifier reads compressed
   points. The contract reads ABI words. Prove both decode to the same
   messages and hash the same byte strings. Start the forward argument
   with a native success, before assuming any encoder succeeds. In the
   other direction start with *arbitrary caller bytes* and recover a
   native proof whose encoding is exactly those bytes.
2. **Prove each generated block implements one reference step.** At
   each boundary state which memory words represent which Lean values,
   what remains live and what failure means. Prove the next block
   preserves that relation or leads to rejection. Show it terminates.
   Compose these local proofs through the final pairing and ABI return.
3. **Prove the complete source interface.** Evaluate the VK constructor
   and derive the data seen by the verifier. Check its constructor probes
   and immutable binding. Derive assembly entry from the Solidity
   dispatcher and ABI checks. Relate every exit to the specified return
   or rejection under the stated external operation model.
4. **Transfer the result to Rust output.** Compare both original token
   streams and parsed programs for each file under the same input and
   mode. Prove once that a passing check preserves every constructor
   and call observation. Require this check on each generated Rust bundle.

For example, suppose three identities evaluate to `a, b, c` and only
`b` uses a selector. The reference weights them by `y², y, 1`. The main
bucket gets `y²a + c` and the selector gets `yb`. The verifier negates the
main bucket for `expected_eval`. QVM can skip a row in the main bucket
if it accounts for the skipped power. Direct can emit the terms out of
order if each retains its original weight and destination. Even at `y = 0`
they must give `−c` and `0`. [Lean checks the fold identity](../Midfall/Compiler/QuotientFold.lean).
We still need to show that the emitted code obtains the right `a, b, c`
and puts the answers in the correct words without corrupting live data.

The [checked Solidity interface](../Midfall/Compiler/Solidity.lean)
already ties both files to generation. The remaining semantic proof
must connect their executions to the native verifier. Prove agreement
for each mode independently and derive the cross-mode theorem.

## What is already here?

Follow this path before changing the generator.

| Link | Existing code | Assessment |
|---|---|---|
| Reference | [`verifyNative` and `verifyMsgs`](../Midfall/Halo2/Exec/Native.lean), [`decodeCalldata`](../Midfall/Lowering/Calldata.lean) | Preserve both interfaces. One consumes compressed bytes and checks exhaustion. The other operates on decoded messages. The repacker needs its own theorem. |
| Input to output | [`GenInput`, `generate`, `renderOf`](../Midfall/Generator/Certified.lean#L72), [`generateAll`](../Midfall/LoweringV2/Generated.lean#L127) | Good starting point. `generate` derives the VK payload and fingerprint, then plans, compacts, lays out and renders. `GeneratedBy` alone reuses the plan's VK payload. Anchor the certificate one level earlier. |
| Output validity | [`generator_certified`](../Midfall/Generator/Certified.lean#L3877), [`ValidV3`](../Midfall/LoweringV3/Statements.lean#L3635) | Seven parts cover provenance, input pins, program checks, no writers, environment, payload and scope. Many program obligations are executable. Two ostensibly input-side bounds reach into generation. The checked prototype takes these out of the caller's obligations. |
| Program identity | [`Program.lean`](../Midfall/LoweringV2/Program.lean#L59), [`GenAst.lean`](../Midfall/Lowering/GenAst.lean), [`CertScan.lean`](../Midfall/Generator/CertScan.lean) | `constTableOf` re-reads rendered text. `codegenAgrees` compares tokens. `codegenStruct` compares parsed regions. Some construction and checking share the same printer/parser. None gives a semantics to the whole Solidity file. |
| Verification algorithm | [`LoweringEquivalenceV3`](../Midfall/LoweringV3/Statements.lean#L3927), [`BlockLive.lean`](../Midfall/LoweringV3/BlockLive.lean) | Preserve rejection, completion, two outcomes and totality as separate obligations. The body runs at `r.prog vkAddr 0`, after entry. Conditional soundness, conditional completeness and totality in this semantics are valuable. |
| Native bridge | [`EndToEndV3`](../Midfall/LoweringV3/Statements.lean#L4059), [`FinalClaims.lean`](../Midfall/LoweringV3/FinalClaims.lean#L74), [`EndToEndAlgebra.lean`](../Midfall/LoweringV3/EndToEndAlgebra.lean#L4616) | `end_to_end_of_lowering_correct` still takes `PrepareLogSlots`. The available derivation asks for `LinearizeQueryMap`. Plan generation alone cannot justify a fact about all runtime queries. |
| Dispatcher and IR | [`ShellModel.wrap`](../Midfall/Yul/ShellModel.lean#L316), [`IRCheck.irCheck_sound`](../Midfall/Yul/IRCheck.lean#L579), [imported IR witness](../Midfall/Instances/ImportedIR.lean#L442) | Reuse selector, call-value and ABI rejection lemmas. The sound check requires literal runtime AST equality and matching layout. The witness exercises empty calldata on a historical object. Neither establishes a successful path for these two builds. |
| Source context | [`DeploymentV2`](../Midfall/LoweringV2/Statements.lean#L1119), [`EntryFrameV3`](../Midfall/LoweringV3/Statements.lean#L3761) | Derive the modeled VK data and hash from the returned key image. Derive entry memory, free pointer, selector and call value from the source interface. |

The name [`generator_correct_V3`](../Midfall/Generator/Certified.lean#L3934)
is easy to overread. Its proof applies `lowering_correct` to
`generator_certified`. The [current gates](../Midfall/LoweringV3/FinalClaims.lean)
explicitly allow `sorryAx`. The [register](../SORRY.md) at this revision
lists **88** rows across the project. The [dependency check](certified-compiler/README.md)
found **30 distinct admitted lemmas** reachable from `generator_correct_V3`,
split between 17 for generation and 13 for lowering. Counting these
misses entire proof obligations supplied as hypotheses or omitted from
the statement, including the source wrapper and native proof transport.

The [baseline](../BASELINE.md) records important changes relative to the
Rust merge base and the drift from `main`. The historical
[Moonlight artifact](MOONLIGHT-ARTIFACT.md) also has a different generator
and profile. Freeze this branch first. Any port to another revision needs a
new input and source identity and a fresh certificate.

## Repair decisions

### 1. Check generated data and prove the checker sound

Start with the QVM pilot [`CheckedGenerator.lean`](../Midfall/Compiler/CheckedGenerator.lean).
On top of the existing raw generator, check the count bound, the actual VM
stack bound, all scalar VK header fields, the program predicates, gas and
exit scans, fit and absence of writers. Reuse the proofs of the payload
point and length facts, domain and layout. Recover
the universal generated-stack premise using determinism of `generate`.
This avoids proving that every intermediate template builder always
satisfies every scan, while preserving the exact successful output.

For Direct, port the missing program, planner, memory binder and typed
Yul emitter. Replace the VM-specific checks with checks on the Direct
expression trees, constant table, memory, function calls and fold sites.
The [shared fold proof](../Midfall/Compiler/QuotientFold.lean) already
relates the two schedules to the reference's grouped linearization fold
given the correct evaluated identities. Prove the evaluation, addressing
and execution obligations separately for each mode.

This changes the compiler's success domain. Keep a separate **coverage**
theorem and report any new rejection on the corpus. Give production checks
typed errors, derive sufficient scan fuel from the syntax, and return
evidence for each success. A caller cannot be asked to supply
`ValidV3`, a successful scan, a stack bound on a future output, or a
proof that the produced program is already correct. Fix a concrete
backend for algebra, codecs and hashes once. Its laws still need proofs.

### 2. Prove transport and settle exceptional cases

The [transport prototype](../Midfall/Compiler/Transport.lean) isolates the
exact residual obligation. With the codec and five wire-layout facts,
successful encoding suffices for `verifyNative` and `LeanAccepts` to agree
even on a rejected proof. Full transport is equivalent to `AcceptedWire`,
which asks that each **accepted** native proof decode under the planned
wire slots. In the other direction `raw_iff_exists_native` already proves
that every accepted raw input is the exact encoding of an accepted native
proof and public inputs, under the stronger codec laws. This does not imply
all native successes are encodable. A proof of the stronger native read
schedule property is one sufficient route.
This lets both modes share a proof without first proving a statement about
all arbitrary linearizations.

| Where the current argument stops | Direction at risk | Required decision for the unchanged Lean reference |
|---|---|---|
| [`SoundSide`](../Midfall/LoweringV2/Statements.lean#L1185) excludes a specific lookup panic. A denominator `f_j(x) + β` can vanish. The emitted quotient uses products. | A return must imply Lean accepts. | Emit a guard for exactly the denominators the Lean execution would invert, or prove why every such call rejects. Check it even on paths with no successful Lean snapshot. |
| [`ChallengesGood`](../Midfall/Lowering/Inv.lean#L692) requires `x^n ≠ 1` and `x ≠ 0`. The Lagrange path rejects roots. At zero, rotation labels can denote the same point. | Lean success must give a returning run. Partition arguments in either direction also need care. | Implement and verify exceptional behavior matching Lean, or prove rejection in Lean for every affected input. An extra target-only rejection is insufficient. |
| [`PrepareLogSlots`](../Midfall/LoweringV3/EndToEnd.lean#L872) relates dynamic reads to static slots. | An accepted native proof must first be encodable. | Establish the schedule from a reachable trace **before** assuming encoding succeeds. Account for all commitment and point identifications. |

[`kzgPartitionBridge_false_at_x0`](../Midfall/LoweringV3/EndToEnd.lean#L957)
proves a mismatch for abstract queries. It does not exhibit a successful
real Keccak proof. Conversely, small probability cannot prove a universal
iff. Test the case splits with controlled challenges and prove the lemmas
for the real hash. Assess `x = 0` on the soundness path too. `SoundSide`
alone does not give `x ≠ 0`.

**Decision gate.** First target compatibility with the fixed reference.
If a fixed layout cannot encode what the native verifier accepts, change
the layout/dispatcher or keep the precise conditional result. A separate,
explicitly versioned strict verifier can reject exceptional cases on both
sides and prove agreement with the old verifier on the common domain.
Do not silently substitute that theorem for equivalence to this port.

### 3. Put a single typed program behind the complete source bundle

Give the VK layout, word constants, immutable references, labels and
quotient program one typed representation. Generate typed assembly and a
small fixed Solidity wrapper from it. Require Rust and Lean to agree on
every token except comments and formatting. Bind each raw file separately
to its own exact bytes. Prove that serialization is parsed back by a strict
grammar with the intended binding, literal and builtin semantics. Cover
both constructors, public getters, dispatcher, wrapper locals and the
whole assembly region. Eliminate permissive string fallbacks. Continue
checking the old templates as a migration test. The older
[IR blindness example](../Midfall/Instances/IrCheckBlindness.lean) concerns
`Surface.irCheck`, which checks names. Keep it distinct from the later
[`Yul.IRCheck.irCheckCore`](../Midfall/Yul/IRCheck.lean#L480). The latter
proves equivalence for a literal runtime match. Its [artifact gate](../Midfall/Yul/IRCheck.lean#L787)
actually requires a mismatch in the diagnostic matcher on the historical
dispatcher. A helper call and an inlined shift need an inlining proof.
The creation scan checks syntax. It cannot establish which bytes a
constructor returns on each reachable execution.

### 4. Prove behavior of all parsed files

Complete the [source semantics](certified-compiler/SPEC.md#5-source-semantics-and-the-body-proof)
for the accepted Solidity subset. Use the actual Yul statements and
prove the wrapper establishes their entry conditions. Verify key data
accesses, copied QVM instruction bytes, Direct tables, external operation
arguments and status handling. The key constructor's returned image is
part of the verifier's input data. Its production and interpretation
stay in scope even though checking a deployment transaction does not.

Publish one theorem from successful generation to `SourceCorrect`
and a corollary from successful checking of a supplied source bundle.
Extend both to [the M9 profile](certified-compiler/IVC.md#2-exact-equivalence-claim).
A source checker must reject any byte mismatch in any required file.

## Implementation sequence and exit criteria

Each row produces a reviewable result. Names starting with `CC.` are
proposed. Keep new claims in fresh modules beside the existing frozen
statements. Retain counterexamples and negative tests throughout.

**Automate the execution steps before scaling up the proofs.** State each
block's result in terms of its inputs, outputs, live memory and failure
behavior. Let Lean derive the intermediate states from the actual code.
Write the mathematical argument once per operation, helper or loop
invariant. If inserting a redundant local binding requires another
handwritten proof step, improve the shared rule before repeating it
across blocks. Keep exact artifact checks sensitive to every byte change.

| Step | Work and reusable entry points | Evidence required to exit |
|---|---|---|
| **0. Freeze** | Record the profiles and manifests in the [spec](certified-compiler/SPEC.md). Audit the theorem closures. Match each fixture to its own key, proof and artifact. | A reproducible successful and failing example on the same build, exact identities and a list of residual hypotheses. |
| **Proof automation across stages** | Pilot the [three reusable proof methods](certified-compiler/EXECUTION.md#proof-automation) on the generator, emitted Yul and quotient expressions. Run each pilot before expanding its corresponding proof family. | Reuse the same proof on a second example and on a behavior-preserving edit. A changed result or failure path must be detected. |
| **1. Checked generation** | Use the checked compiler API for QVM, literal Direct and optimized Direct. Prove the checks reflect their propositions. | Prove success for every advertised input and a closed successful instance per target. Extend both obligations through M9. |
| **2. Protocol compatibility** | Implement the exceptional-case decisions above and [query correspondence](../Midfall/LoweringV3/KzgQueryMap.lean#L1543). Prove the transport theorem from native reads and the strict ABI theorem separately. | `native_iff_encoded` for arbitrary proof bytes, including encoding failure. No residual `PrepareLogSlots`, `LinearizeQueryMap` or proof-dependent side condition in the unqualified result. |
| **3. Body proof** | Reuse the V3 composition under common hypotheses. Prove the [two refinements](certified-compiler/QUOTIENTS.md) of one quotient contract. | Universal rejecting and returning observations and honest existence for both modes. Kernel audit of both applications of the generic theorem. |
| **4. Source proof** | Relate serialization, source constructors, public methods and embedded assembly to the certified body and native proof transport. | `SourceCorrect` on the exact base pair. Mutating the source or build ID invalidates the original binding. |
| **M9. IVC verifier** | [I0–I7](certified-compiler/IVC.md#3-proof-work) extend the checked generator, source semantics, transport, evaluator and parity checker. | A generic widened proof, base reduction, paired F2 evidence and audit of every supported build. |
| **Rust parity across stages** | Capture independent renders, implement identical repairs in Rust, align both lowerings and prove the [comparison and transfer theorems](certified-compiler/SPEC.md#10-rust-and-lean-source-parity). | Compare two files for inline builds and three for pinned QVM, with exact per-run provenance. Every mismatch blocks release. |
| **5. Final release** | Independently audit the source and parity theorems, check the file consumer in CI and repeat on a second circuit with different quotient and PCS shapes. | C0–C2 coverage proofs, N1–N2 closed witnesses, B1 pairing review and V1 independent audit, including Rust parity and M9. |

**Work inside steps 2 and 3**

1. Follow `tp_computes`, `tp_poison` and `tp_blockProgS`. Establish the
   exact transcript preimages, digest, read order, canonical scalar/point
   checks, truncated challenges and cursor. Propagate failure without
   assuming an accepted trace.
2. For `lag_blockSim` and `lag_blockProgS` prove the domain recurrence,
   batch inversion with zero cases, modexp, denominator scratch ownership
   and the actual postcondition used by the next block.
3. For `q_blockSim` and `q_blockProgS` prove both implementations of
   `QuotientContract`. Direct needs [expression, memory, site and family
   proofs](certified-compiler/QUOTIENTS.md#4-direct-proof-work-packages).
   For QVM validate the quotient VM
   **semantically**. Relate each decoded instruction and constant to a
   field expression with a symbolic stack, scratch, cursor and bounds.
   Prove the final expression equals the generator's ordered quotient
   fold, including lookups, permutation, selector folding and challenges.
   Connect that interpreter to the emitted Yul loop by induction with a
   decreasing byte/segment measure. Reuse [`Qvm.lean`](../Midfall/Lowering/Qvm.lean),
   [`VmBuilder`](../Midfall/Generator/Quotient/VmBuilder.lean) and
   [`VmValidator`](../Midfall/Generator/Quotient/VmValidator.lean). A stack
   check, disassembly or randomized evaluation alone cannot prove this.
4. For `pcs_blockSim` and `pcs_blockProgS` map each query by index
   through linearization, commitment identity, evaluation, rotation,
   first occurrence, grouping, dummy entries and final MSM. Prove each
   rotation equality iff point equality under the precise order,
   residue and nonzero hypotheses. Treat collisions separately. Discharge
   the nonempty-permutation premise of `upstreamDatum_of_validV3` or
   implement the empty case. Reuse the same correspondence for step 2.
5. Close the four `block_live_case_*` lemmas for transcript, Lagrange,
   quotient and PCS **on all reachable entries**, including partially
   failed paths. Derive progress, strict success and rejection from a
   shared execution invariant. Audit the existing VK loading, final
   pairing and trace-return proofs after every representation change.

A new compiler invariant may justify a stronger *internal* induction
hypothesis derived from successful generation. It cannot become an
unproved condition on the source context or particular proof. Preserve the
old proof statements as historical targets if a stronger invariant is
needed. Track the new closure directly.

## How long with AI?

These historical ranges predate the mandatory Rust parity and M9 work.
Re-estimate the additional work after P0 measures the differences in
both modes. The original ranges are measured in **elapsed
time from kickoff**. Do not add the rows. They assume senior engineers
who already know Lean, access to AI coding tools and fast local builds,
one production profile, both inline quotient modes and a pinned
Solidity subset. The three-person case splits responsibility between
the protocol and Lean verifier, generation and Yul proofs, and the
Solidity source interface. All three review the trust boundary.

| Deliverable in both modes | Three engineers with AI | One engineer with AI |
|---|---:|---:|
| Checked generation with input, layout, payload, program and artifact invariants, plus successful witnesses. No execution claim yet. | 4–8 weeks | 2–4 months |
| Native iff generated Solidity source for the restricted grammar, including exceptional paths and the two body proofs | 6–12 months | 12–24 months |

These are engineering estimates for the source release. There is no
controlled productivity measurement on this repository. The quickest
first result is a partial QVM generator theorem, which already has a
[checked prototype](../Midfall/Compiler/CheckedGenerator.lean).
The first row assumes we keep that partial-compiler approach. Promising
coverage of every currently successful raw build requires additional
proofs. A fixed circuit pilot alone does not establish generic coverage.

AI can help port the Direct AST, generate local proof scripts, reduce
repeated instruction cases, produce validation hints and run regression
checks. The schedule depends mainly on whether the mathematical statements
are true of the existing algorithms and how much proof automation
can be reused for the emitted Yul. Re-estimate after exercising
source initialization, a complete loop and the ABI failure paths.

The [historical ledger](ETA.md) illustrates the variance. One session
closed the dialect determinism proof previously budgeted at two to five
sessions. Another produced 825 lines of reusable lemmas without closing
any registered proof. The ledger was [retired](design.md#L2727) under
the later work-package plan. At this revision, 135 non-merge commits
dated November 22–24 touch `LoweringV3/TranscriptRows.lean`, yet
`tp_computes` and `tp_poison` remain [open](../SORRY.md#L109).
Commits do not measure agent hours or how close a theorem is to completion.

### Two-week calibration

Use the same Poseidon key and setup throughout. Start three bounded
experiments and record wall time, engineering hours, failed approaches,
kernel dependencies, tested artifact hashes and the exact residual goals.

| Experiment | Evidence to collect by day 10 |
|---|---|
| Direct | Generate a nontrivial Direct expression from real metadata, validate its reads, coefficient indices, global weight and destination, and prove its relation to the reference, including `y = 0`. |
| Protocol | Prove a transcript read through decoding, hash preimage and failure continuation. Trace one native accepted read schedule. Classify the exceptional cases and identify any changes to the reference or emitter. |
| Source | Prove the VK constructor returns the intended data, then connect a verifier dispatcher branch to the parsed Yul, including memory, return data and rejection of a changed file. |

Measure how many distinct expression forms, loops, external calls and
wrapper cases each result covers. Forecast repeated cases from those
measurements. Budget unresolved semantic questions separately. Retain
the full source claim even if early proofs cover only a fragment.

## First engineering decision and stopping rule

Use the same setup for the QVM and Direct source proofs. Connect the
VK constructor, immutable binding, a rejecting malformed call and one
successful call. Settle the zero-challenge and lookup behavior against
the pinned reference. Repair discrepancies before scaling automation.

Stop after the [source release gates](certified-compiler/SPEC.md#9-certificate-contents-and-release-gates)
pass for both generators across the [required builds](certified-compiler/IVC.md#1-supported-builds),
including P0–P4, C0–C2, N1–N2, B1, V1 and M9. Point-pair accumulators, fixed-base tails,
additional instance shapes and Moonlight remain separate profiles.
