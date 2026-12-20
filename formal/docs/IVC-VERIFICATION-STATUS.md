# Midfall Solidity verifier — formal verification status

> [!NOTE]
> This report records the review before commit [5b72485c](https://github.com/EYBlockchain/midfall/commit/5b72485cc5a7471e2568aa25043a709e73a15db5). That commit published the referenced proofs and resolved the [pairing trace](../Midfall/Compiler/Coverage/SyntaxTwoLeafRoute.lean#L35-L54) described as incomplete in section 5. See the [current verification scope](IVC-VERIFICATION-SCOPE.md) for the updated results and remaining work.
>
> The original review used local logs and generated files under `formal/.lake/ivc-comparison/`. Their names appear in code formatting below. The repository includes the [snapshot equality proof](../scripts/ivc_inputs/ArtifactIdentity.lean#L22) and the [production source comparison](IVC-SOLIDITY-DIFF.md).

**We have formally verified the checked Lean compiler against the Lean verifier, including the IVC accumulator and external quotient evaluator, at the Solidity source level.**

We have also established concrete, kernel-checked IVC examples on a public test setup.

**The historical Rust-generated IVC contract and the production EVM bytecode are not yet fully formally verified.**

I have written a detailed [verification scope document](IVC-VERIFICATION-SCOPE.md) with links to the relevant proofs.

This assessment includes the latest uncommitted working-tree developments beyond commit `78a23e5d`.

---

## 1. What have we formally verified?

| Component | Status | Main Lean statement |
|---|---|---|
| Compiler correctness | ✅ Proved | [Decider.certified_compiler](../Midfall/Compiler/Decider/Certificate.lean#L92) |
| Exact generated Solidity files | ✅ Proved | [Decider.check_exact](../Midfall/Compiler/Decider/Certificate.lean#L97) |
| Solidity acceptance iff Lean acceptance | ✅ Proved | [Decider.check_files](../Midfall/Compiler/Decider/Certificate.lean#L110) |
| Plain verifier equivalence to `verifyNative` | ✅ Proved | [Decider.check_plain](../Midfall/Compiler/Decider/Certificate.lean#L126) |
| IVC accumulator-aware verification | ✅ Proved | [Decider.verify](../Midfall/Compiler/Decider/Native.lean#L50) |
| Arbitrary caller calldata and encoding | ✅ Proved | [Decider.Execution](../Midfall/Compiler/Decider/Execution.lean#L39) |
| Termination, determinism and rejection | ✅ Proved | [Solidity.Exact](../Midfall/Compiler/Observation.lean#L42) |
| Constructors, VK loading and initialization | ✅ Proved | [Decider.SourceAPI](../Midfall/Compiler/Decider/Certificate.lean#L44) |
| External quotient evaluator | ✅ Proved | [Evaluator.Public](../Midfall/Compiler/Evaluator/Public.lean#L105) |
| Agreement between compiler modes | ✅ Proved | [Agreement.widened](../Midfall/Compiler/Coverage/SyntaxStageAgreementWide.lean#L81) |
| Successful compilation throughout the restricted input domain | ✅ Proved | [Coverage.widenedCoverage](../Midfall/Compiler/Coverage/SyntaxStageDelivery.lean#L88) |
| Source receipt correctness | ✅ Proved | [Receipt.sound](../Midfall/Compiler/Delivery/Receipt.lean#L40) |
| Production setup evidence transfer | ✅ Conditional | [Production.joint_start](../Midfall/Compiler/Production/Batch.lean#L90) |
| Concrete two-leaf IVC test setup | ✅ Proved | [TwoLeaf.closed_pair](../Midfall/Compiler/Coverage/Vm/TwoLeafJoint.lean#L40) |
| Concrete IVC acceptance and rejection | ✅ Proved | [TwoLeaf.wideClosed](../Midfall/Compiler/Coverage/SyntaxTwoLeafWitness.lean#L33) |
| Batched G1 validation optimization | ✅ Local proof | [IVCBatch.equivalent](../Midfall/Compiler/PointCheck/BatchCertificate.lean#L35) |

The green statements hold within their formal models and stated hypotheses.

## 2. What exactly does the main theorem say?

The most important file is **[Decider/Certificate.lean](../Midfall/Compiler/Decider/Certificate.lean#L110)**.

In simplified mathematical notation, given a successfully checked source bundle and a compatible execution environment, we have proved

$$
\forall \pi,u,\quad
\operatorname{LeanVerify}(\pi,u)
\iff
\exists cd,\;
\operatorname{Encode}(\pi,u)=cd
\land
\operatorname{SolidityAccepts}(cd).
$$

We also have the converse for arbitrary caller-supplied calldata.

$$
\forall cd,\quad
\operatorname{SolidityAccepts}(cd)
\iff
\exists \pi,u,\;
\operatorname{Encode}(\pi,u)=cd
\land
\operatorname{LeanVerify}(\pi,u).
$$

This establishes the following properties.

- **Soundness relative to Lean.** Every accepted Solidity call corresponds to an accepted Lean proof.
- **Completeness relative to Lean.** Every accepted Lean proof of the configured arity can be encoded into an accepted Solidity call.
- **Termination.** Every in-scope verification call terminates.
- **Determinism.** There is a unique execution observation.
- **Success.** The contract returns precisely ABI-encoded `true`.
- **Rejection.** Execution reverts or halts without committing world changes.
- **Malformed calldata.** The statements cover callers bypassing our encoder.

The exact definitions are [Execution](../Midfall/Compiler/Decider/Execution.lean#L39), [Accepts](../Midfall/Compiler/Decider/Runtime.lean#L91) and [Yes / No](../Midfall/Compiler/Dispatch.lean#L129).

## 3. What have we proved specifically for IVC?

There is significant recent progress here that the existing progress document has yet to reflect.

### Concrete IVC witnesses

The current working tree contains kernel-checked proofs for a two-leaf IVC example with a public test setup.

| Property | Proof |
|---|---|
| Leaf circuit at k = 19 and decider at k = 20 share consistent setup parameters | [TwoLeafJoint.lean](../Midfall/Compiler/Coverage/Vm/TwoLeafJoint.lean#L40) |
| Full 1,048,576-element decider basis | [TwoLeafSetup.lean](../Midfall/Compiler/Coverage/Vm/TwoLeafSetup.lean#L26) |
| Both outer proofs verify | [TwoLeaf.outer](../Midfall/Compiler/Coverage/SyntaxTwoLeafVerdict.lean#L34) |
| Carried opening accepts or rejects as expected | [PairChecks.lean](../Midfall/Compiler/Coverage/SyntaxTwoLeafPairChecks.lean#L48) |
| Native batched verifier produces opposite verdicts | [TwoLeaf.verdict](../Midfall/Compiler/Coverage/SyntaxTwoLeafVerdict.lean#L48) |
| Exact calldata encoding | [TwoLeaf.encoded](../Midfall/Compiler/Coverage/SyntaxTwoLeafCalls.lean#L44) |
| Generated evaluator is actually invoked | [TwoLeaf.pinnedClosed](../Midfall/Compiler/Coverage/SyntaxTwoLeafPinned.lean#L32) |
| Nontrivial accumulator and widened verification hypotheses | [Wide.twoClosed](../Midfall/Compiler/Coverage/Vm/WideF2.lean#L50) |

### Four compiler modes

[TwoLeaf.wideClosed](../Midfall/Compiler/Coverage/SyntaxTwoLeafWitness.lean#L33) establishes concrete witnesses for all four targets.

| Target | Generation | Receipt | Initialization | Acceptance | Rejection |
|---|---|---|---|---|---|
| Inline QVM | ✅ | ✅ | ✅ | ✅ | ✅ |
| External pinned QVM | ✅ | ✅ | ✅ | ✅ | ✅ |
| Direct | ✅ | ✅ | ✅ | ✅ | ✅ |
| Optimized Direct | ✅ | ✅ | ✅ | ✅ | ✅ |

The [Replay structure](../Midfall/Compiler/WidenedWitness/Replay.lean#L99) specifies precisely what these witnesses contain.

**This is important because it establishes non-vacuity.** We have proved that concrete IVC inputs satisfy the hypotheses of the general compiler theorem.

There are two limitations.

- The setup is a deliberately public test setup.
- The external evaluator witness uses a [one-byte test image](../Midfall/Compiler/WidenedWitness/Replay.lean#L29) for runtime hash and length. The formal execution interprets the generated evaluator source.

### IVC batching versus separate verification

The IVC Solidity verifier combines the outer opening and carried accumulator opening into one batched pairing check.

The exact equivalence theorem uses that same [batched Lean reference](../Midfall/Compiler/Decider/Native.lean#L36).

We additionally proved the relationship to the two separate reference checks.

| Statement | Status |
|---|---|
| Both separate checks pass ⇒ batched check passes | Proved |
| Batched check passes ⇒ both separate checks pass or `AlphaCollision` | Proved |
| At most one exceptional batching scalar for fixed prepared inputs | Proved |
| Unconditional equivalence to both separate checks | Not established |
| Cryptographic probability bound on the exception | Not established |

See [Production/Batch.lean](../Midfall/Compiler/Production/Batch.lean#L44).

## 4. What are the assumptions?

### A. Mathematical and cryptographic backend

[BackendLaws](../Midfall/Compiler/Public/Semantics.lean#L28) requires:

- Appropriate prime-order groups and an admissible pairing.
- Correct G1 encoding and decoding.
- Correct modeled EIP-2537 operations.
- A deterministic external gas oracle.

We have constructed a [mathematical backend satisfying these laws](../Midfall/Compiler/Backend/Laws.lean#L46).

The actual pairing implementation inside an Ethereum client remains outside the proof.

### B. Trusted setup

[Coherent](../Midfall/Compiler/Public/Setup.lean#L94) establishes algebraic consistency of the supplied setup.

For production, the proof requires the correct pairing result on the exact setup query, or the corresponding external evidence satisfying:

| Assumption | Meaning |
|---|---|
| `Law` | The pairing operation implements the required mathematical operation. |
| `Observed` | The recorded response was produced by that operation on the specified query. |
| `Represented` | The supplied G2 point has the required mathematical representation. |

See [Production/Report.lean](../Midfall/Compiler/Production/Report.lean#L55-L65).

The ceremony's trustworthiness and secrecy remain external assumptions.

### C. Supported compiler domain

The generation coverage theorem requires:

- A well-formed supported circuit and verification key.
- Supported query structure and dimensions.
- A compatible setup.
- A legal compiler target.
- The supported 12-word point-and-scalar accumulator encoding.
- Additional scalar-size and rotation restrictions.

The definitions are [Advertised](../Midfall/Compiler/Coverage/Domain.lean#L87), [Circuit](../Midfall/Compiler/Coverage/Key.lean#L47) and [Rotation.Fits](../Midfall/Compiler/Coverage/Rotation/Envelope.lean#L32).

Coverage of the original unrestricted advertised domain remains open. Lean has established counterexamples to that broader claim in [LimitsV1.lean](../Midfall/Compiler/Coverage/LimitsV1.lean#L64) and [SitesV1.lean](../Midfall/Compiler/Coverage/SitesV1.lean#L58).

### D. Solidity execution environment

The source theorem assumes:

- Zero call value for the verification equivalence.
- A valid 160-bit VK address.
- Correct VK runtime data.
- A distinct and compatible external evaluator address.
- Matching evaluator runtime hash and length.
- Availability of modeled external operations.
- Calldata below the $2^{36}$-byte operational bound.

See [Site.lean](../Midfall/Compiler/Decider/Site.lean#L59) and [Context.lean](../Midfall/Compiler/Decider/Context.lean#L47).

### E. Lean axioms

I independently rechecked the main theorem dependencies with Lean 4.35.0.

The successful theorem roots use at most:

- `propext`
- `Classical.choice`
- `Quot.sound`

**No `sorryAx` or native proof axioms occur in the successful compiler and IVC witness roots I checked.**

The check logs are available for the compiler (`scope-axioms.log`), coverage and generation (`scope-syntax.log`) and concrete witnesses (`scope-vm.log`).

## 5. What remains unverified?

| Claim | Status |
|---|---|
| Exact historical Rust-generated IVC Solidity contract implements the Lean verifier | ❌ Open |
| Exact regenerated production-key bundle has a closed Lean certificate | ❌ Open |
| Rust and certified Lean generator semantic equivalence | ❌ Open |
| Production ceremony evidence completely discharged in Lean | ❌ Open |
| Exact terminal pairing execution trace for the concrete IVC witness | ⚠️ Incomplete |
| Batched G1 optimization integrated into whole-contract correctness | ⚠️ Local proof only |
| Every rejection returns the documented typed Solidity error | ❌ Not guaranteed |
| Solidity compiler preserves the verified source semantics | ❌ Outside current theorem |
| Actual deployed EVM bytecode implements the verified source | ❌ Outside current theorem |
| Real gas sufficiency and gas forwarding | ❌ Outside current theorem |
| Correctness of actual Ethereum precompile implementations | ❌ Outside current theorem |
| Cryptographic soundness of the entire Halo2 and IVC protocol | ❌ Outside this compiler proof |
| Correctness of the application-specific circuit and public-input meaning | ❌ Outside this compiler proof |

### A concrete outstanding Lean proof

I reproduced a compilation failure in [SyntaxTwoLeafRoute.lean](../Midfall/Compiler/Coverage/SyntaxTwoLeafRoute.lean#L35-L54).

It currently has a deterministic timeout, a call-value equality type mismatch and a rejected `sorryAx` dependency for `Outer.path`.

Failure log (`scope-syntax-SyntaxTwoLeafRoute.log`)

This concerns the stronger statement connecting the actual execution trace to the exact recorded terminal pairing request. The independently checked acceptance and rejection theorems remain valid.

## 6. Where does our actual Midfall contract stand?

| Artifact | Assurance level |
|---|---|
| [Historical Rust IVC contracts](../../proofs/solidity-verifier/target/ivc-keccak-solidity-dump) | Reproduced byte-for-byte by the original Lean generator |
| Original Lean-generated contracts (`legacy`) | File equality formally proved (`ArtifactIdentity.lean#L18`) |
| Regenerated checked production-key contracts (`repinned`) | Successful checked generation with externally computed setup evidence, compiled and deployed locally |
| Public test IVC builds | Closed Lean source-level correctness witnesses |
| Production deployed bytecode | No end-to-end formal certificate |

For the production regeneration, we verified the real SRS digest, all 1,048,576 basis-point aggregates and the pairing equation using Rust. The Lean projection theorem (`Projection.lean#L83`) connects this computation to the full generator conditional on those facts.

The [ten source differences](IVC-SOLIDITY-DIFF.md) prevent direct transfer of the checked compiler theorem to the historical contract.

## 7. Recommended remaining verification roadmap

| Priority | Work | Completion criterion |
|---|---|---|
| **P0** | Finish and integrate the outstanding Lean proofs | Clean build, including the terminal pairing trace, with audited axiom dependencies |
| **P1** | Certify the exact production IVC setup | Concrete leaf and decider setup evidence bound to their actual keys |
| **P2** | Certify the exact production Solidity bundle | A theorem about the three specific release files and their evaluator pin |
| **P3** | Integrate the batched G1 optimization | Whole-source correctness theorem covering the optimized generated contract |
| **P4** | Resolve Rust parity | Align both generators and certify their outputs, or separately prove historical acceptance equivalence |
| **P5** | Establish bytecode correctness | Connect the verified Solidity and Yul semantics to the installed EVM bytecode |

I would prioritize **P0–P3** to release a formally verified, Lean-generated IVC Solidity source bundle. P4 is necessary if we also want to certify the existing Rust-generated implementation. P5 is necessary to claim end-to-end verification of the deployed contract.

---

**The strongest accurate public claim today is:**

> We have formally proved in Lean that the checked Solidity verifier compiler preserves the acceptance semantics of the Lean Halo2 verifier, including the accumulator-aware IVC decider and external quotient evaluation, under explicit setup and execution assumptions. We have established concrete accepting and rejecting IVC witnesses across four compiler modes using a public test setup. Certification of the exact production artifacts and deployed EVM bytecode remains outstanding.

I performed targeted Lean checks using the existing build libraries. I did not perform a clean rebuild of the entire repository.
