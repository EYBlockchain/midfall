# Certified compiler proof register

[Operational plan](EXECUTION.md) · [Release specification](SPEC.md) · [Proof audit](../../scripts/CompilerAudit.lean)

**M9 and R1 remain open.** Lean proves semantic preservation for every
successful checked build of the [base compiler](../../Midfall/Compiler/Codegen/Certificate.lean)
and the [widened compiler](../../Midfall/Compiler/Decider/Certificate.lean).
The checked outputs include the exact verifier and key, plus the evaluator
for external QVM. The [native reference](../../Midfall/Compiler/Decider/Native.lean)
agrees with the pinned native verifier on the plain profile. It checks
one batched equation on the accumulator profile.

These soundness theorems take a successful build or a successful check.
They do not establish coverage of an independently specified domain.
The [coverage and witness gates](EXECUTION.md#coverage-and-closed-witnesses)
and [independent release audit](EXECUTION.md#independent-release-audit)
remain mandatory. The [Rust parity work](SPEC.md#10-rust-and-lean-source-parity)
has separate ownership. No Rust verdict or source match follows from a
Lean-only certificate. The release boundary is Solidity source including
inline Yul. Bytecode compilation, chain deployment and gas are outside it.

| Task | State | Current evidence | Remaining work |
|---|---|---|---|
| A0 | Checked | [Digest conversion](../../Midfall/Lowering/VkDigest.lean), library imports and independent audit. | Recheck on every integration. |
| T1–T2 | Reusable rules present | [Lean bind and failure rules](../../Midfall/Compiler/Runs.lean) and [Yul sequence composition](../../Midfall/Compiler/Sequences.lean). | Record [pilot evidence](EXECUTION.md#review-rule) separately. Reuse these rules on the repaired paths and distinguish semantic preservation from source parity. |
| A1 | Checked for QVM | [Input](../../Midfall/Compiler/Input.lean) and [output](../../Midfall/Compiler/Validation.lean) reflection theorems. | The new API verifies exact finite data directly, so universal point-encoder premises are unnecessary for V3 validity. Execution still requires interpreting codecs. |
| A2 | Checked for QVM | [`compileVm_ok` and `checkVmFiles_iff`](../../Midfall/Compiler/Compile.lean). | The Poseidon test key and exact sources passed. Modifying either source was rejected. |
| W0 | Checked | [`raw_iff_exists_native` and `transport_iff_acceptedWire`](../../Midfall/Compiler/Transport.lean). | Obtain the stated codec laws for each concrete backend. |
| W1 | Checked | [Native read counts and grouping](../../Midfall/Compiler/NativeSchedule/Bridge.lean) and [compiler transport](../../Midfall/Compiler/Wire.lean). | The compiler checks the opening schedule, including the zero-point case. This establishes coverage for every accepted native proof of the checked profile under the stated codec laws. |
| W2 | Checked for successful builds | [Classification](../../Midfall/Compiler/Decider/Classify.lean), [repaired Lagrange](../../Midfall/Compiler/Weights/Source.lean) and [operational theorem](../../Midfall/Compiler/Decider/Execution.lean). | Keep the native failure semantics fixed through coverage and parity. |
| Q0–Q1 | Checked at the arithmetic input boundary | [Operand binding](../../Midfall/Compiler/Weights/Link.lean), [native rows](../../Midfall/Compiler/VmExecution/Native.lean) and [commitment](../../Midfall/Compiler/Commitment.lean). | Supply the actual native algebra trace and its memory image. |
| T3, Q2 | Checked for accepted QVM programs | [Opcode execution and callbacks](../../Midfall/Compiler/VmExecution/Certificate.lean), [guarded path](../../Midfall/Compiler/VmExecution/Guarded.lean). | Maintain fail-closed checks on all new instructions. |
| Q3–Q4 | Checked for literal Direct | [Direct generation](../../Midfall/Compiler/DirectGenerated.lean), [structured families](../../Midfall/Compiler/DirectFamilies/Execution.lean) and [memory](../../Midfall/Compiler/DirectLive.lean). | Matching the Rust vector and helper paths wherever Rust selects them is required for release. Extend the proofs to those paths. |
| Y0 | Checked for both modes | [Admission](../../Midfall/Compiler/Admission.lean) and [preflight](../../Midfall/Compiler/PointCheck/Certificate.lean). | At a matching key address and with the stated codec and call laws, all further cases have a valid envelope and valid raw points. |
| Y1–Y5 | Checked for successful builds | [Input reader](../../Midfall/Compiler/Decider/Read.lean), [stage composition](../../Midfall/Compiler/Decider/Join.lean), [execution](../../Midfall/Compiler/Decider/Execution.lean). | Reproduce against final witnesses. |
| S1–S2 | Checked for successful builds | [Source scopes and memory](../../Midfall/Compiler/Decider/Inspect.lean), [constructors](../../Midfall/Compiler/Decider/Deployment.lean), [installation](../../Midfall/Compiler/Decider/Start.lean), [dispatch](../../Midfall/Compiler/Decider/Calls.lean). | Verify audited signatures independently. |
| P0–P1 | Open | [Rust export](../../../proofs/solidity-verifier/tests/artifact_export.rs) and [Lean repairs](../../Midfall/Compiler/Stamp.lean#L38). | Generate from identical inputs and implement the four repairs below in the Rust emitter for both modes. |
| P2 | Open | [Rust QVM](../../../proofs/solidity-verifier/src/lowering/quotient_numerator/vm/mod.rs) and [Rust Direct](../../../proofs/solidity-verifier/src/lowering/quotient_numerator/direct/emit.rs). | Match all emitted tokens and bindings in each mode, including optimized Direct and both VKs. |
| P3–P4 | Open | [Existing parser](../../Midfall/Compiler/Source.lean) and [historical fixture checks](../../Midfall/Generator/YulGolden.lean). | Prove full-file comparison and semantic transfer. Require paired regeneration, mutation tests and an exact certificate for each output. |
| I0–I1 | Partial | [Profile](../../Midfall/Compiler/Decider/Profile.lean), [request](../../Midfall/Compiler/DeciderRequest/Format.lean), [historical F2 key](DeciderInput.lean). | Obtain the independent F2 proof, public inputs and common setup. The historical export alone lacks those witnesses. |
| I2–I3 | Checked for successful builds | [Binding](../../Midfall/Compiler/Decider/Inspect.lean), [carried state](../../Midfall/Compiler/Decider/Carrying.lean), [receipt](../../Midfall/Compiler/Delivery/Receipt.lean). | Prove issuance in C2. |
| I4–I5 | End-to-end soundness checked | [Evaluator](../../Midfall/Compiler/Evaluator/Public.lean), [batched pairing](../../Midfall/Compiler/Batch/Certificate.lean), [native comparison](../../Midfall/Compiler/Decider/Native.lean). | Audit the two separate-check corollaries on actual F2 calls. |
| I6–I7 | Partial | [Widened source theorem](../../Midfall/Compiler/Decider/Certificate.lean) and [plain reduction](../../Midfall/Compiler/Decider/Plain.lean). | Audit the bridge to legacy statements and obtain independent parity evidence. |
| C0 | Version 1 frozen, review outstanding | [Domain](DOMAIN.md), [F1](../../Midfall/Compiler/Backend/Poseidon/Setup.lean), [scalar boundary](../../Midfall/Compiler/Coverage/LimitsV1.lean) and [two opening shapes](../../Midfall/Compiler/Coverage/SitesV1.lean). | Resolve the scalar bound, single-site commitments and rotations that agree modulo the domain. The current universal success statement for v1 is false. Check the retained circuits against any reviewed revision. |
| C1–C2 | Partial | [Protocol and admission](../../Midfall/Compiler/Coverage/Metadata.lean), [wire extents](../../Midfall/Compiler/Coverage/TranscriptSize.lean), [KZG grouping](../../Midfall/Compiler/Coverage/Pcs/NativeWidth.lean), [stable layout](../../Midfall/Compiler/Coverage/Pcs/Reservation.lean), [key](../../Midfall/Compiler/Coverage/VkAdvertised.lean), [query binding](../../Midfall/Compiler/Coverage/Flow/BindCheck.lean), [arithmetic VM](../../Midfall/Compiler/ArithmeticEvidence.lean), [header](../../Midfall/Compiler/Coverage/SyntaxPackage.lean) and [issuance](../../Midfall/Compiler/Coverage/Receipt.lean). | [Native opening clauses](../../Midfall/Compiler/Coverage/Rotation/Repeat.lean) suffice for grouping. Compose the remaining syntax, binding, execution, selection and budget proofs. Issuance still depends on successful generation. |
| N1 | Partial | [Kernel F1 native verdicts](../../Midfall/Compiler/Backend/Poseidon/Native.lean), [two setup formats](../../Midfall/Compiler/Backend/Poseidon/Calls.lean) and [pinned evaluator](../../Midfall/Compiler/WidenedWitness/PoseidonReplay.lean). | Supply final generation and close the source witnesses on the same builds for all four F1 targets. |
| N2 | Partial | [Opposite carried calls](../../Midfall/Compiler/CarriedExample/Calls.lean). | Obtain independent F2 and close generation, receipt, setup, installation, two unique runs and final-pairing rejection on each build. |
| B1 | Checked against a stated operation law | [Production transfer](../../Midfall/Compiler/Production/Joint.lean), [F1 exact response](../../Midfall/Compiler/Production/Poseidon.lean), [negative controls](../../Midfall/Compiler/Production/Controls.lean) and [two domain sizes](../../Midfall/Compiler/Production/TestPair.lean). | Bind the actual production evidence for F2 and audit. G2 representation and faithful implementation of the pairing operation are explicit external obligations. |
| V1 | Open | [Axiom checks](../../scripts/CompilerAudit.lean). | Independently reproduce each claimed signature, input, artifact, source transfer and witness. |
| M9 | Open | [Exit criteria](IVC.md#4-m9-release-gate). | Audit I0–I7 and all required builds. An accepted outer proof with an invalid inner opening must exercise final rejection. |
| R0–R1 | Release open | [Base compiler theorem](../../Midfall/Compiler/Public/Correct.lean#L91) and [transport](../../Midfall/Compiler/Wire.lean). | Audit both generators' release artifacts and block release until P0–P4 and M9 pass. |

## Current proof obligations

On December 20 the active release gates remain C0–C2, N1–N2, B1, V1,
M9 and R1. The original domain and its counterexamples are unchanged.
The following results have passed individual Lean checks. They await
integration and independent audit.

* The [external selection proof](../../Midfall/Compiler/Coverage/External/Total.lean)
  and [inline arithmetic proof](../../Midfall/Compiler/Coverage/Vm/RuntimeCheck.lean)
  handle generated QVM arithmetic, including which evaluator is selected
  by the probe. The remaining work includes closing the shared source
  checks and deriving a sufficient budget for final issuance.
* [Direct records](../../Midfall/Compiler/Coverage/Record/Complete.lean)
  pass the fold validator. This covers the actual gate selectors, the
  permutation, lookup and trash callbacks, global indices, and weights.
  [Direct payloads](../../Midfall/Compiler/Coverage/Literal/Validate.lean)
  pass the key table validator given the common layout checks.
* [Shared test setup](../../Midfall/Compiler/Coverage/Seeded/Setup.lean)
  derives the full evaluation basis and monomial agreement for the
  downsized domain from the grid and the same public test scalar.
  An independent F2 proof run is in progress. Native outputs are inputs
  to the witness work. N1 and N2 each still require four closed same-build
  pairs of source runs, through setup, issuance and exact file checks.
  The pinned cases include the evaluator. The changed F2 case must reach
  final pairing. B1 requires the matching G2 and operation evidence.
* V1 must independently check the theorem types and axiom closures,
  regenerate both generators' outputs and verify source transfer under
  the restricted formatting equivalence. M9 and R1 depend on that audit.

## Coverage integration

The [raw QVM generation proof](../../Midfall/Compiler/Coverage/Relative/Generate.lean)
handles both requests, including the original size limit. The
[checked plan](../../Midfall/Compiler/Coverage/Relative/Plan.lean) also needs
[space for the call and the opening shape](../../Midfall/Compiler/Coverage/Payload/Bound.lean).
The [counterexamples](../../Midfall/Compiler/Coverage/LimitsV1.lean)
and [rotation tests](../../Midfall/Compiler/Coverage/SitesV1.lean) still
block unrestricted v1 coverage. C0 remains open pending review.

The [proposed input checks](../../Midfall/Compiler/Coverage/Rotation/Profile.lean)
count the permutation products, lookups and advice sites. They require at
least one multi-open commitment and distinct signed rotations modulo the
domain wherever two different rotations occur. They allow repeated uses
of the same rotation. [The roots proof](../../Midfall/Compiler/Coverage/Rotation/Roots.lean)
uses the exact order of ω to characterize field equality in both directions.
The [envelope](../../Midfall/Compiler/Coverage/Rotation/Envelope.lean)
uses the sufficient call-space condition `n + 8200 ≤ 2^31`. This includes
all `n ≤ 2^26`. The extra headroom has only been proved for call size,
not every subsequent operation. [Kernel examples](../../Midfall/Compiler/Coverage/Rotation/Examples.lean)
cover F1, the envelope's endpoints, the three exclusions and an always
failing compiler. None of these edits change domain 1.

The [stage theorem](../../Midfall/Compiler/Coverage/Ending/Last.lean) reduces
the remaining parser, read, quotient, and terminal checks on such plans
to the two PCS runs. It checks the single-opening and batched pairing
layouts, the carried-point helpers, their memory protection, and the
exact inlined batch code, including the domain tag. These proofs have
passed individual kernel checks. Full integration is in progress.

The [typed family compiler](../../Midfall/Compiler/CallbackDirect.lean)
gives Direct its second attempt. The first successful result is kept
by [public release](../../Midfall/Compiler/Public/Build.lean) and by the
[widened compiler](../../Midfall/Compiler/Decider/Compile.lean), including
optimized Direct. Include fallback selection, the typed callback,
and extended parser and opening budgets in paired regeneration.

The [relative QVM planner](../../Midfall/Compiler/ArithmeticPlan.lean)
binds the symbolic packet to the actual memory and the same execution
checks. The [selection rule](../../Midfall/Compiler/Public/Build.lean)
keeps the original output when it passes. For pinned calls the
[probe](../../Midfall/Compiler/Decider/Compile.lean) selects the evaluator
independently of the supplied pin. A coverage proof must still show that
selection succeeds at the advertised budget for every supported pin.

The [replay proof](../../Midfall/Compiler/Coverage/External/Progress.lean)
derives untrusted-call progress from the symbolic arithmetic run, including
unaligned reads of packed words. [Caller and callee validation](../../Midfall/Compiler/Coverage/External/Validate.lean)
also needs the generated evaluator source and arithmetic proofs.
[Pin independence](../../Midfall/Compiler/Coverage/External/Independence.lean)
holds for every evaluator check. The loader reserves one additional
zero word after the relative QVM program so the last unaligned read fits
even with no trailing commitments. The opcode length excludes that word.
On the historical F2 key the relative program had 22,859 bytes. The old
1,024-step fallback replay failed on it. The new bound of 196,200 passed.
This test is a diagnostic, separate from a closed F2 witness.

The [scratch calculation](../../Midfall/Compiler/Coverage/Pcs/Requirements.lean)
tracks rotations, powers and evaluation sets. The
[spill layout](../../Midfall/Compiler/Spill.lean) relocates these three
arrays together past the trace word when one exceeds the legacy capacities
of 28, 65 and 56 words. The old layout remains unchanged when they fit.
[Both layout checks](../../Midfall/Compiler/Coverage/Arena/Memory.lean) now hold for every placement meeting the derived scratch bound. The [exact KZG calculation](../../Midfall/Compiler/Coverage/Pcs/Emit.lean) includes the unused trace pass and checks its cursor against the number of nonidentity terms. [Precompile coverage](../../Midfall/Compiler/Coverage/Pcs/Complete.lean) tracks every supplied commitment and the expansion into quotient limbs. [Placement](../../Midfall/Compiler/Coverage/Placement.lean) discharges both obligations for the QVM plan. This remains separate from proving execution of those blocks. Include emitted layout,
QVM selection and the zero-instance and unused-column cases in paired
regeneration. A passing source check alone leaves C1 and C2 open.

## Public interface

Use [CertifiedCompiler](../../scripts/CertifiedCompiler.lean) and
[DeciderCompiler](../../scripts/DeciderCompiler.lean) to issue or check
the source receipts. The additional `check-vk-limit` operation enforces
the 24,576-byte key data limit on the checked bytes including the sentinel.
The [source constructor](../../Midfall/Compiler/KeyConstructor.lean)
proves exact returned bytes with word-safe arithmetic. The independent
`deploymentCheck` is proved equivalent to the previous stricter gate.
At 128 fixed and 64 permutation commitments, the commitments alone fill
24,576 bytes before the sentinel and header. Source correctness makes no
claim that such an object can be deposited on a chain.

The intermediate executable entry points are `Solidity.stamp` and
`Solidity.stampPair` in [Stamp.lean](../../Midfall/Compiler/Stamp.lean).
`b.stamped gi` returns the two exact byte arrays, including these four
changes to the baseline verifier.

1. Before loading the VK, check each raw G1 commitment with a one-term
   MSM of scalar zero. This tests the input encoding even when later
   logic omits the point. The call uses VK scratch space that the VK
   copy overwrites. This increases execution cost. The theorem assumes
   the stated BLS precompile model and sufficient gas.
2. Skip batch inversion at `xⁿ = 1`. The common factor then vanishes,
   and the native Lagrange values are zero. No branch excludes a
   challenge because it is unlikely.
3. Reject a zero compressed lookup denominator before evaluating
   either numerator. This matches the native error that a
   denominator-cleared identity alone would miss.
4. [Keep a separate slot for L₀ when the public vector is empty](ZeroInstances.md).
   The allocator already reserves it. The arithmetic loop and emitted
   address of the inverse must use the same extent.

The intermediate [guarded emitter](../../Midfall/Compiler/Bundle.lean)
implements changes 2–4. The stamp reparses the final file, compares
the unexpanded AST and the closed program, and proves the comparison
for every immutable address. `Stamped.reduce` reduces source
equivalence to execution from the transcript onwards. All earlier
failures have a unique reverting observation, with rollback. The
register tracks the remaining work on the continuation.

[Solidity.lean](../../Midfall/Compiler/Solidity.lean) provides `Solidity.compile`,
`Solidity.pair` and `Solidity.checkFiles`. A successful compilation
proves source agreement and the relevant mode's certificate. Pair
success additionally proves equal encodings and equal Lean acceptance
predicates for all inputs. The proof of `key_execution` starts at
the assembly statement of the parsed key constructor and works from
any initial memory. The source certificate covers the wrapper and body through native
acceptance on successful builds. [Runtime composition](../../Midfall/Compiler/RuntimeGoal.lean)
and [backend measurements](BACKENDS.md) are separate experiments.

## Verification history

- Base `e4a2f045`. 17 admitted dependencies of `generator_certified` and
  13 of `lowering_correct`. The combined closure contained 30.
- A0. `bash scripts/verify.sh --quick` passed. Re-elaborating
  `Midfall/LoweringV3/FinalClaims.lean` reported 29 for the old combined
  theorem after the scalar conversion proof. The old V3 theorem remains open.
- A1–A2. `lake build Midfall.Compiler.Compile` and
  `lake env lean -DautoImplicit=false scripts/CompilerAudit.lean` passed.
  The Poseidon test-SRS input passed the finite profile, layout, key, domain
  and payload checks. No native axioms occur in the checked compiler roots.
- The A2 fixture regenerated both files, rejected altered files and passed
  the EthereumJS replay on Prague and Osaka. The demo uses a known test
  scalar and a separate Rust ceremony run. These tests do not prove machine
  semantics or model equality across different setup parameters.
- Q1 and T3. The library and its separate dependency audit passed through
  [SegmentExamples](../../Midfall/Compiler/SegmentExamples.lean). The kernel
  checked four arithmetic segments and eight refusals. The examples isolate
  the local instruction bytes. They cover gate indices 4–7 of 11 and make
  no claim about the other identities or the Solidity program.
- The joint Poseidon fixture passed both compilation paths. The QVM plan has
  11 gates, 7 permutation rows, 3 lookup rows and 1 trash row. The checker
  validates the inline/interpreted order, callback markers, the actual
  88-byte program and sparse gaps. The Direct implementation reuses the
  structured weighted family emitter and generates each gate literally.
  Its larger runtime is expected. Its VK payload, sources and calldata
  reproduced the standalone Direct run. Both fresh outputs passed the
  Prague and Osaka replay, with the same test calldata.
- S1 and key execution. The library, compiler audit and quick checks
  passed through the key constructor. The new paired API regenerated the
  same verifier bytes for both modes. It checked the parsed 90 and 119
  constants and 74 and 72 main statements respectively. The fixture
  rejected altered constructor checks, cross-mode keys, a wrong INVALID
  prefix and trailing input. The joint replay passed on both forks.
- W1 and Y3. The library and standalone audit passed the native opening
  schedule, both transport directions, symbolic arithmetic execution,
  key loading and shape checks. The Poseidon schedule has 19 initial
  G1 reads and 48 evaluations, followed by a G1, three opening scalars
  and a final G1. The exceptional grouping at zero is checked too.
  The old squared-power loop admission was discharged, including the
  zero base, and a separate linearization theorem reads the actual
  native power from a successful algebra trace.
- Lookup guards. The first guarded fixture contains one check on
  each path, with 58 resolved input cells. It rejects the old unguarded
  source. Test SRS runtime sizes at this milestone were 13,221 bytes for
  QVM and 15,897 for Direct. Both passed Prague and Osaka replays.
- The domain-root repair changed the verifier runtimes to 13,233 and
  15,912 bytes. The preflight adds another 124 bytes in each mode.
  The four pairs passed both fork runs. The updated fixture checks
  inversion changes and missing or modified point checks. The following
  SHA-256 values are for the generated test-SRS source files at this milestone.

| Mode | Halo2Verifier.sol | Halo2VerifyingKey.sol |
|---|---|---|
| QVM | `96eaaf2f9a99ecc7d60565a194296c4bfb1054601d5f33603a470111f95aedcd` | `9da55165cde0382e9b8a6f483b0ac364981d6b3a2d594b6e5665e4e60a6eecb7` |
| Direct | `b5b34513e8038879e9179aaa34d03e18d9559dd6ccde892ac702f863b99e5576` | `acb3943a2e7fef3a4e5fa7f48222f0a6dd22f30938f9658e2264461c8593359c` |
