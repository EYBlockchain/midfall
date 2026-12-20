# Execution plan for the certified verifier compiler

[Contract](SPEC.md) · [Quotient interfaces](QUOTIENTS.md) · [M9 IVC](IVC.md) · [Design](../CERTIFIED-COMPILER.md)
· [Progress and proof dependencies](PROGRESS.md)

**Finish at Solidity source equivalence, including all embedded Yul.**
Certify the base QVM and Direct emissions against `verifyNative` and
[the M9 IVC builds](IVC.md#1-supported-builds) against the Lean batched
reference. Start with the same Poseidon key and test SRS for
both modes. Keep ceremony builds separate. Release requires the
[source theorem](SPEC.md#4-source-execution-and-equivalence), its audited
witnesses and [Rust and Lean source parity](SPEC.md#10-rust-and-lean-source-parity).
For each mode both generators must independently emit the same verifier
and VK plus the evaluator when external, including all Yul, modulo
only comments and formatting. M9 blocks the final R1 gate. R1 also
requires [generic coverage and closed witnesses](#coverage-and-closed-witnesses),
the production pairing review and an [independent audit](#independent-release-audit).

Do not schedule E0–E2. EVM bytecode validation, deployment, gas analysis
and verification of `solc` are outside this project. Existing replays are
optional diagnostics. QVM instruction bytes are verifier data interpreted
by the generated Yul. Their decoding and execution remain in scope.

## Execution rules

1. Read this file and the progress register. Check the branch, local
   changes, Lean pin and fixture identities. Work in `formal/` for Lean
   and [`proofs/solidity-verifier/`](../../../proofs/solidity-verifier) for Rust.
   Preserve historical baselines, statement fingerprints and unrelated edits.
2. Select the first open task with satisfied dependencies. Independent
   tasks may proceed while a build runs. If a proof fails, reduce the
   statement to a counterexample or the next missing lemma and record
   that exact dependency. Continue the other work.
3. Use `Midfall/Compiler/` for new library modules and register imports in
   `Midfall.lean`. Use Lean's kernel for concrete propositions as well as
   generic ones. Run `lake build Midfall.Compiler.<Module>` on a change
   and `lake env lean -DautoImplicit=false scripts/CompilerAudit.lean`
   after building its dependencies. The audit explicitly names the
   exported roots. Inspect their types separately for new premises.
4. Run `bash scripts/verify.sh --quick` for integration and
   `bash scripts/verify.sh` for the full gate. If a registered proof is
   filled, regenerate or reconcile `SORRY.md` with the elaborated sweep
   and inspect the diff. A passing legacy gate still allows unfinished
   proofs on its own roots. Do not add new admissions, axioms, native
   decision procedures or implicit trusted solvers to the compiler.
5. Track soundness, domain coverage, closed existence proofs and runtime
   regressions separately. Record the exact command, result, remaining
   hypotheses and next obligation for each [required cell](IVC.md#1-supported-builds).
   No cell can pass from a conditional theorem or a replay alone.
6. Work through failure cases first. For a proven difference repair both
   emitters, rebind both source bundles and retain the counterexample as a regression.
   If the user must change a compatibility requirement, keep the affected
   release open. Do not assume a challenge is generic, restrict caller
   bytes to the encoder's image or infer a protocol theorem from tests.

## Proof automation

Keep the public theorem about observable behavior. A proof that lists
every intermediate variable in its statement still duplicates the code
even when a tactic writes all the `intro` and `obtain` steps. Retain
existing trace lemmas as internal adapters where downstream proofs use
them. Write new callers against stage contracts. Preserve already checked
proofs and pilot each technique on a real obligation before scaling it up.

### T1. Compose Lean operations

Start with [`generate_spec`](../../Midfall/Generator/Certified.lean#L163).
Give `Except` bind, pure, guards and errors reusable simplification rules.
For instance, a successful bind gives a successful first operation and
a successful continuation on its result. An error can arise in either.
Use a local simplification set or a small tactic to derive these facts
from the actual `do` block. Stop unfolding at calls with proved contracts.
For stateful reads retain the cursor, state changes and errors. For
`foldlM`, prove one invariant rule over a prefix and its remaining input.

Use the rule on a second generator path. Insert a pure intermediate bind
in a test variant and reuse the same proof. A failing first operation
must bypass the continuation. A later failure must still propagate.
Keep provenance and byte equality explicit in the public result.

### T2. Drive Yul proofs from the emitted syntax

Start from the actual generated block. Follow the [`wp_run` example](../../Midfall/Yul/WpTacTest.lean#L48)
and [VK loading proof](../../Midfall/Yul/VKP.lean#L290). Use the existing
weakest-precondition engine to introduce local variables, split guards
and calculate memory updates. Add reusable helper contracts and
[memory rules](../../Midfall/Yul/Word.lean#L260) for exact and disjoint
accesses. Leave unresolved aliasing as an explicit goal. Supply a
[loop invariant and decreasing count](../../Midfall/Yul/LoopRule.lean#L307)
once per loop. Keep the protocol relation and arithmetic bounds visible.

Pilot on one transcript read and reuse the rules on the next read.
Prove success and rejection, including the resulting cursor. Derive
all-run safety with [`wpSS_sound`](../../Midfall/Yul/Wp.lean#L414).
Prove existence separately with [`wpSS_exists_C`](../../Midfall/Yul/VKP.lean#L430)
and verified liveness of the relevant calls. A missing external response
can make a universal postcondition vacuous. A changed load offset must
fail the original check or expose a new proof obligation.

### T3. Check quotient programs by reflection

Define one mathematical interpretation of the supported expressions.
Prove each QVM instruction or Direct operation preserves it, then prove
one checker theorem by induction over the program. Feed the checker the
independent source manifest and the real decoded instructions or Direct
sites. Derive the correspondence for every valuation. Reuse
[`Fold.same_bucket`](../../Midfall/Compiler/QuotientFold.lean#L202)
after checking the evaluations, destinations and powers. Use the kernel
to verify the evidence. Keep unknown operations and missing cases visible.

Run the same theorem on two expression shapes in each mode. Changing a
coefficient, operand, destination or exponent must invalidate the original
evidence. Prove that the emitted Yul performs the checked operations.
An intermediate representation alone cannot establish source execution.

### Review rule

For each pilot record the reusable rule, its two applications, a
behavior-preserving variant and a negative control. Use test variants
without changing frozen production fixtures. Recompute certificates for
changed bytes. Reuse the semantic proof across equivalent variants.
When a second proof repeats the first instruction by instruction, factor
out the common reasoning before adding more instances. If a case needs
manual reasoning, identify the distinct invariant or semantic gap.
Review the actual obligations and kernel dependencies. Shortening a
script by hiding a copied program in a macro does not meet this goal.

## Coverage and closed witnesses

These are required work packages. Names below describe target declarations.
Use the [coverage contract](SPEC.md#required-compilation-coverage) and
[witness contract](SPEC.md#kernel-checked-non-vacuity) as their types.

**C0. Freeze the domain.** Publish a versioned table of input clauses
and a Lean `Advertised` predicate independent of the compiler. Separate
shared key, domain, SRS and feature conditions from mode-specific input
bounds, placement and accumulator geometry. Specify supported expression
forms, query shapes, literal and optimized Direct options, and pin format.
Give each clause a name and a boundary test. Prove membership of F1
and the additional P4 circuits on their applicable rows. Check F2
membership against the same frozen clauses when I1 supplies its inputs.
Freeze the common domain used for cross-mode
agreement. A predicate defined as the intersection of successful runs
would make this proof circular.

**C1. Cover the base compiler.** Prove success from the input forwards.
For each partial function prove that its input invariants produce a
result satisfying the next invariants. Reuse T1 to compose the lemmas.

1. Derive admission, count bounds, wire schedule, VK and layout from C0.
   Derive bounds on emitted sizes, indices and live memory from the input.
2. Prove the QVM planner emits decodable operations with bounded stack
   and scratch. Prove the Direct planner resolves every site, coefficient
   and helper. Prove selection and validation for the actual optimizer
   options, including the specified literal cases.
3. Prove the repaired emitters produce accepted syntax, bindings and
   memory checks. Derive enough fuel for every recursive pass from
   input size bounds. Compose through [the final release gate](../../Midfall/Compiler/Public/Build.lean),
   [optimized validation](../../Midfall/Compiler/Optimized/Source.lean)
   and [receipt issuance](../../Midfall/Compiler/Codegen/Receipt.lean).
   Derive check success by the exact-file and receipt lemmas.
4. Instantiate correctness and [agreement](../../Midfall/Compiler/Codegen/Certificate.lean)
   with the resulting builds. Test that replacing a compiler with
   `fun _ => none` makes the coverage goal false on a proved member.

**C2. Cover the widened compiler.** Reuse C1 for shared stages. Start
at [`Decider.generate`](../../Midfall/Compiler/Decider/Compile.lean).
Derive target admission, planning, variant selection, stages, reader and
final inspection. Include the 12-word layout and accumulator scratch,
the external evaluator's generation, pin-preserving re-render, caller
frame and ordered triple. Close the widened receipt theorem on every
[M9 cell](IVC.md#1-supported-builds), including pinned QVM without an
accumulator. Prove the base reduction and refusal of external Direct.

**N1 and N2. Close the witnesses.** Start with the small
[profile](../../Midfall/Compiler/Backend/ExampleProfile.lean) and
[opposite calls](../../Midfall/Compiler/Backend/ExampleCalls.lean).
Close the remaining final generation premise. Then instantiate C1 on
F1 and C2 on the widened F1 and F2 builds. Reuse the generic source
theorem to construct the initialized context and observations from
the concrete native verdicts and encodings. Include the F2 inner failure
at the final pairing as specified in [I5–I7](IVC.md#4-m9-release-gate).

Use kernel reduction for small checks. For large fixtures split byte
arrays, parses, hashes and arithmetic into sections with proved boundary
states. Check each section by reflection and compose by a proved fold
lemma with exact consumption. Bind the concatenation to the independent
input and actual output bytes. An external tool may propose intermediate
values. Lean verifies the initial state, each transition and the final
result. Reuse the same lemmas across circuits. Keep evaluation time,
memory and failed stages in the log. A timeout leaves the witness open.

**B1. Discharge or expose production assumptions.** Implement the
[pairing contract](SPEC.md#production-pairing-boundary) at the consumer.
Prove a closed instance for a public-point encoding of the test setup
and a generic transfer theorem for the named external implementation.
Bind the reported response to the exported frame. Exercise changed
points, mismatched SRS, substituted frames, malformed or negative replies
and absent evidence. Check that no unproved production obligation is
reported as discharged. Keep public test and production records separate.

## Rust and Lean parity work

**P0. Reproduce the two generators independently.** Extend the
[Rust artifact exporter](../../../proofs/solidity-verifier/tests/artifact_export.rs)
to call the [production renderer](../../../proofs/solidity-verifier/src/builder/render.rs#L35)
for the two base inline modes with a separate VK. Run the Lean release
path on the same canonical inputs. Capture unedited bytes and manifests
in separate directories per case, language, mode and placement. Pin all
[`BUILD_ID` inputs](../../../proofs/solidity-verifier/src/lowering/artifacts.rs#L110).
Record the initial differences before making repairs. The
[legacy artifact gate](../../scripts/artifact_gate.sh) allows a different
`BUILD_ID` and compares a stored fixture. Neither exception applies here.

**P1. Implement identical repairs in Rust.** Update the production
[verifier template](../../../proofs/solidity-verifier/templates/contracts/Halo2Verifier.sol#L217)
and its render model. Place the following operations in the common path
for both modes. Keep the native verifier fixed.

| Position | Rust change and Lean reference | Required regression |
|---|---|---|
| Before VK loading | Match the [raw G1 checks](../../Midfall/Compiler/PointCheck/Program.lean#L55), including the length guard, point offsets, zero-scalar MSM, scratch reuse and failure branch. | Valid points pass. Truncated data, malformed points and a bad otherwise unused point reject. |
| [Lagrange evaluation](../../../proofs/solidity-verifier/templates/partials/verifier/Lagrange.yul#L38) | Emit [the same conditional inversion](../../Midfall/Compiler/Weights/Source.lean#L25) when `x_n_minus_1` is nonzero. | Test a domain root and a non-root with controlled challenges. Match zero Lagrange values at a root and preserve ordinary failure handling. |
| After Lagrange, before either numerator | Resolve the same lookup operands in Rust and emit [the same ordered zero checks](../../Midfall/Compiler/DirectFamilies/Guard.lean#L40). | Exercise zero, nonzero and absent denominators. Match the exact rejection path. |

Reproduce all three changes in the Rust generator itself. Never fix
differences in a comparison script. Regenerate affected current fixtures,
review their diffs and reconcile the [template digest](../../../proofs/solidity-verifier/tests/template_digest.rs)
and provenance pins. Keep original outputs as versioned negative controls.
Any subsequent repair must pass the same process in both languages.

**P2. Close mode-specific differences.** Compare each complete file at
the first differing token and syntax node. Align QVM instruction selection,
helpers, constant pools and VK packing. For Direct implement the Rust
recognizers, literal and optimized code paths, helpers, order and layout per
[the two quotient plans](QUOTIENTS.md#6-release-theorem-and-tests).
Repeat until all differences are comments or formatting. Extend each
affected execution proof to the actual final output.

**P3. Prove the comparator.** Implement the [section 10 relation](SPEC.md#10-rust-and-lean-source-parity)
in Lean. Extend the [current scanner](../../Midfall/Compiler/Source.lean#L55)
to handle block comments and legal line endings consistently in both
parsers. Retain original token spellings before normalization and parse
the verifier and VK separately. Prove the checker iff theorem and equality
of constructor, dispatcher and Yul execution observations. Add the exported
roots to the [compiler audit](../../scripts/CompilerAudit.lean).

**P4. Enforce parity for every release.** Add a required paired generation
job alongside the Lean-only audit. It must run without `solc`. For each
inline base case run both languages for QVM, literal Direct and optimized
Direct. Compare the verifier and VK separately for each target and its
exact options. Extend this job in I7 to the entire
[M9 matrix](IVC.md#1-supported-builds), including the third file of each
pinned QVM build. Use Poseidon and a second circuit with a different PCS
and quotient shape. Exercise the [foreign-field helpers](../../../proofs/solidity-verifier/tests/foreign_field_fixture.rs)
on a compatible input and confirm that both optimized paths were selected.
Save each run's inputs, revisions, output bytes and comparison results.
Report the mode, file, location in each source and first mismatching tokens
or binding. A missing tool, input, run or fixture must fail the required job.

- Accept whitespace, indentation, line ending and comment changes at legal
  boundaries after rebinding the new bytes. Test both Solidity and Yul,
  including line and block comments. Ensure a line ending never changes
  which tokens a line comment consumes.
- Reject renamed bindings, equivalent numeric spellings, changed string
  contents, merged or split tokens, reordered statements, missing guards,
  altered `BUILD_ID`, VK words, QVM bytes, Direct coefficients, swapped
  roles or modes, trailing tokens and malformed comments. Include a
  comment delimiter inside a string. Mutate each file independently.
- Check that old certificates reject even formatting-only edits. Exercise
  the same generic checker on every release pair, including new circuits.
  Keep both parity and native source equivalence mandatory.

## Independent release audit

**V1. Reconstruct the claim from the consumer's inputs.** Use a clean,
pinned build and a separate Lean audit module importing the public
theorems. An independent reviewer must reproduce these steps for the
base path, M9 and Rust parity. Keep the expected statements and required
rows under review separately from the implementation.

1. From the checked request, files and declared environment, derive
   both directions of native equivalence, an exact preimage for every
   accepted raw call, native nonacceptance on encoding failure and a
   unique terminating observation on every in-scope call. Construct the
   initialized context. Repeat on the coverage theorem with no generation
   premise and on each closed witness with no premises at all. Check
   that source acceptance depends on parsed source execution, and the
   native verdict on the pinned verifier. Inspect definitions as well
   as theorem types for circular predicates and hidden success conditions.
2. For M9 check base reduction, accumulator decoding, the α calculation,
   both separate-check corollaries and the exact batched result. Derive
   evaluator correctness from the bound third file. Exercise the real
   caller and evaluator. Reject an assumed `EvalContracts`, an assumed
   absence of cancellation or a dependency on admitted legacy lowering.
3. Rerun P0–P4 and I7 independently. Check that the Rust and Lean inputs,
   options, roles and repairs match. Audit [the comparator](../../Midfall/Compiler/Parity/Check.lean)
   and [semantic transfer](../../Midfall/Compiler/Parity/Transfer.lean)
   for the final source semantics and the widened triple. On the exact
   witness files prove the paired check succeeds and transfer both
   observations to Rust. Reject swapped roles, removed repairs, stale
   receipts and changed evaluator code. Record Rust run provenance and
   native reference fidelity separately. Per-bundle transfer establishes
   no universal theorem about execution of the Rust binary.
4. Register all roots and audit corollaries in
   [`CompilerAudit.lean`](../../scripts/CompilerAudit.lean). Compare their
   types to the reviewed signatures, inspect `#print axioms` and enforce
   `#assert_axioms … [propext, Classical.choice, Quot.sound] native []`.
   A missing root, weakened conclusion, extra premise, stale dependency
   or missing matrix cell fails CI. Run the integration commands in
   [execution rules](#execution-rules) on that same revision.

Publish one record per cell with the domain version, setup format, budget,
theorem names, exact inputs and files, checker results, witness verdicts,
pairing assumptions, axiom reports, negative controls and revision pins.
Separate kernel proofs from runtime evidence. Reopen affected rows when
their inputs, proofs, emitters, models or pins change.

## Work packages and dependencies

Each row names the *result* to close. Future identifiers are targets.
A row is complete only when the exported proof and its required tests
have passed. The register records partial results separately.

Start C0 when A1 and I0 are available. Freeze the clauses before using
compiler results to measure coverage. P0–P4 and R0 first close on the
base profile. I0 and I1 can start as soon as their listed inputs are
ready, independently of P1–P4. I6 and I7 extend the proof and the
paired generator checks to the M9 matrix.

| ID | After | Code and proof | Exit test |
|---|---|---|---|
| A0 | — | Integrate checked generation, transport and quotient fold in the library. Audit each and close `Lowering.feToU256_frToRepr`. | No compiler theorem depends on `sorryAx`. The legacy cone drops by one. |
| T1 | A0 | Prove and reuse rules for Lean monadic execution. | Two paths, redundant bind, early and late failures. |
| T2 | A0 | Apply the existing Yul engine with helper, frame and loop rules. | Two reads, equivalent local edit, rejecting path, offset mutation and an existence proof. |
| A1 | A0 | Check input facts on a concrete generator input and isolate only backend laws that are universal over a codec. Derive `InputProfile` from the checks. | Unsupported shape, mode, count and key fail. Every successful base QVM generation has its original `Generates` proof and `ValidV3`. Q4 covers Direct. |
| A2 | A1, T1 | Return typed failures and bind the exact verifier and VK bytes to a single checked run. Prove both directions of the byte check and characterize new refusals. | A changed byte in either file fails. A genuine build passes. Fuel exhaustion never releases output. |
| P0 | A0 | Pin identical inputs and capture independent Rust and Lean renders. | Both base modes, both files, exact run provenance and a baseline difference report. |
| I0 | A0 | [Widen the input and reference](IVC.md#i0-profile-and-reference). Factor accumulator and evaluator choices out of the base profile. | Clause reports for F1 and F2, base reduction, explicit invalid combinations and stated batching semantics. |
| C0 | A1, I0 | [Freeze the input domain](#coverage-and-closed-witnesses) for every target. | Reviewed clauses, boundary tests and base circuit membership proofs. |
| I1 | I0, P0 | [Regenerate F2](IVC.md#i1-independent-f2-inputs). Check the shared SRS and emit production and seeded test records separately. | Complete two-leaf decider witness, Rust verdicts, mutations and manifests. Mismatched SRS rejected. |
| P1 | P0 | Port all three repairs to the shared Rust emitter. | Both modes exercise each repaired path and its negative controls. |
| W0 | A0 | `Transport` proves raw preimage, encoded iff and reduction of full transport to `AcceptedWire`. | Audit all three independently of lowering and the query map. |
| W1 | W0, T1 | From `verifyNative = .ok ()` obtain the actual compressed read log. Relate `linearize` to the generated queries, preserving rotation equivalence, first occurrence, grouping, quotient labels and all slot widths. | `AcceptedWire` on both planners with no successful-encoding hypothesis. Include exceptional point coincidences. |
| W2 | W1 | Match lookup zero denominators, `x = 0`, and roots of unity. Prove behavior on reachable native traces or repair the generated guards and layout. | No `SoundSide`, `CompleteSide` or proof-specific restriction in the final statement. |
| Q0 | A0 | Prove both schedules implement the reverse grouped fold and validate the index, column and global exponent of every site. | All challenges including zero. Reject missing, repeated, misrouted or misweighted sites. |
| Q1 | Q0 | Compile typed expressions to checked stack operations and Direct operations. Prove the evaluation and stack/frame laws for arbitrary Fr inputs. Prove the resolver against each real source query. | Exact expression equality for all input valuations. No randomized equality assumption. |
| T3 | Q1 | Prove expression checker soundness on a small supported fragment of both modes. | Two shapes per mode, equivalent expression variant and rejected mutations. Expand coverage in Q2 and Q3. |
| Q2 | Q1, T3 | QVM decoding, compaction, pooled constants, immediates, scratch, segments and optimized families. Connect to `VmBuilder` and `VmReference`. | Embedded byte stream decodes to the proved plan. Invalid streams stop. Each stack step and the final result agree with the source expression. |
| Q3 | Q1, T3 | Port the Direct plan, coefficients, slot indices, power table and structured families per [Direct tasks](QUOTIENTS.md#4-direct-proof-work-packages). | `generateVkDirect`, memory and Direct code all use one validated plan. Exercise optimized and literal expressions. |
| Q4 | Q2, Q3 | Introduce mode-indexed validity. Factor out shared ABI, VK, domain, transcript and frame facts. Bind mode, helper bodies and constants. | VM recovers V3. Direct has no VM section. Each produces `WireFacts` and both planners give `SameInterface`. |
| P2 | P1, Q2, Q3 | Align both generators including optimized Direct, QVM and VK layout. | The two independent source pairs per mode agree on the parity corpus. |
| Y0 | A2, T2 | Prove raw point checks, key loading and calldata admission for both repaired modes. | Every early rejection is accounted for and continuing calls reach the transcript with the expected memory. |
| Y1 | A1, T2 | `TranscriptRows` from parser head to the final cursor. Separate malformed inputs and failed external calls from successful paths. | `tp_computes`, `tp_poison`, `tp_blockProgS` and transcript liveness, or their generated-state versions. |
| Y2 | A1, T2 | `LagrangeRows` and `BatchInvert`. Prove word-level denominator construction, inversion with the real modexp call, writes and memory preservation. | `lag_blockSim`, `lag_blockProgS` and Lagrange liveness. |
| Y3 | Q4, T2 | Prove both emitted quotient evaluators implement the common postcondition. Induct on the decoded instruction pointer or Direct loop remaining count. | Both instances of `q_blockSim`, `q_blockProgS` and quotient liveness. No reliance on a dummy VK address. |
| Y4 | W1, T2 | `PcsRows`. Match each query, emitted MSM operation, scratch write and final pairing argument with the Lean execution. | `pcs_blockSim`, `pcs_blockProgS` and PCS liveness on failed and clean paths. |
| Y5 | Y0–Y4, W2 | Compose seven blocks, preserving failure, termination and complete observations. Reuse VK, final pairing and return proofs. | Axiom-clean soundness, completeness, totality and rejection in the actual modeled body for each mode. |
| S1 | A2 | Typed Solidity grammar for both generated files, literals and immutables. Check full parsing and binding. Prove serialization left inverse and operational meaning. | Exact UTF-8 bytes recover the intended executable declarations. No unchecked assembly or trailing bytes. |
| S2 | S1, Y5 | Interpret both source constructors, VK payload and immutable, precompile probes, dispatcher, getters, ABI checks, memory and complete Yul execution. | Derive assembly entry from source. Prove totality and the exact return or rejection on every in-scope call, including malformed calldata. |
| P3 | S1, P0 | Prove the full-file parity checker and preservation of observations. | Kernel-checked iff and transfer lemmas. Positive and negative syntax tests pass. |
| R0 | S2, Q4, W2 | Compose the source proof, native transport and exact file check through [the final generator](../../Midfall/Compiler/Codegen/Certificate.lean). Prove agreement of base QVM and both Direct variants. | Every checked build has source equivalence including encoder failures and a native preimage for each source success. No assumed lowering, read schedule or execution result. C1 discharges generation. |
| P4 | P2, P3, R0 | Transfer R0 to the actual Rust files. Enforce paired regeneration and mutation tests in CI and the target-specific paired check in the release consumer. | QVM and both Direct variants pass for every required base input. Verify all four raw files per target against their own bindings. |
| C1 | C0, A2, Q4, S1, R0 | Prove base compilation and receipt coverage. | Input-derived budget, exact final files, successful checks and agreement on the common domain for QVM and both Direct variants. |
| N1 | C1, R0 | Close base witnesses in the kernel. | One initialized context per build, opposite encoded calls and unique observations on F1. |
| I2 | I0, A2, Q4, P1 | [Bind all generated files](IVC.md#i2-generate-and-bind-every-file) and validate the plan, accumulator layout, evaluator syntax and pins. | Inline pairs and external triples reparse exactly. Swaps, missing roles and incompatible options fail. |
| I3 | I0, Y0, T2 | [Prove raw accumulator decoding](IVC.md#i3-decode-the-accumulator-and-preserve-it) and preservation of both slots. | All flag, limb, point and scalar cases covered. Preserve values through each intervening block. |
| I4 | I2, S1, Y3 | [Prove the pinned evaluator](IVC.md#i4-execute-the-external-evaluator), its source wrapper, frame, interpreter and caller. | Prove totality, exact outputs and rejection. Derive the evaluator contract from generation. |
| I5 | I3, Y4 | [Prove the batched pairing](IVC.md#i5-prove-the-batched-pairing) and its two Rust corollaries. | Exact α and point order. No assumed absence of cancellation. |
| C2 | C1, I1–I5 | Prove widened compilation and receipt coverage. | F2 membership and generic coverage for all legal placements and accumulator cases, including both Direct variants. Prove unsupported combinations fail. |
| I6 | I2, I3, I4, I5, R0, C2 | [Compose widened correctness](IVC.md#i6-compose-the-widened-theorem) with native transport and source initialization. | Audited generic lowering and full-source equivalence for every supported case, with a base reduction. |
| I7 | I1, I2, I4, I6, P4 | [Extend parity and evidence](IVC.md#i7-parity-and-f2-evidence) to every IVC bundle. | Actual Rust and Lean files match. Transfer proofs, nontrivial acceptance, inner failure and mutations pass on F2. |
| N2 | N1, C2, I1, I6 | Close widened witnesses in the kernel. | Pinned F1 and all F2 builds, including the rejecting final pairing and generated evaluator where required. |
| B1 | R0, I6 | Audit setup evidence and prove the pairing transfer for both profiles. | Closed test setup, explicit production obligations, exact response binding and negative controls. |
| V1 | N1, N2, B1, P4, I7 | [Independently audit](#independent-release-audit) the published interface, M9 and Rust parity. | All required rows reproduce on a pinned build with reviewed signatures, clean closures and exact Rust source transfer. |
| M9 | I6, I7, C2, N2, B1, V1 | Close [PLAN-V3 M9](IVC.md#4-m9-release-gate) in the checked compiler. | All widened proof audits and F2 gates pass. Report the evaluator assumption and batching limit. |
| R1 | R0, P4, C0–C2, N1–N2, B1, V1, M9 | Review the source, parity and transfer theorems and certificate consumer for every required build. | All [source release gates](SPEC.md#9-certificate-contents-and-release-gates) pass. Publish the domain, closed proofs, remaining trust and exclusions. **Stop here.** |

## Decision rules for implementation

- Separate **proof search** from **verification**. A proposed optimization
  may be checked by reflection or a replayable derivation. Fail closed
  on an unrecognized operation. A literal implementation may ship only
  where both generators select it and the final sources match.
- Prove new properties on generated reachable states when a legacy
  invariant is too weak. Derive the stronger invariant from actual input
  checks, compiler output or execution. Never hide it in the environment.
- Use exact bytes in statements. Hash equality alone introduces a
  cryptographic hypothesis. Tests may use digests to identify candidates.
- Distinguish checked generation, modeled body execution and exact source
  equivalence. Keep the reference, requested mode, input class and trust
  assumptions fixed. Any downstream use of compiled code trusts `solc`
  and the execution platform. It requires no further work for this release.
