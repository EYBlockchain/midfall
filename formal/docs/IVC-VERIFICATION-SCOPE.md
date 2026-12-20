# What the Midfall IVC Solidity proof establishes

**The checked Lean compiler proves source-level agreement with the Lean IVC decider. The historical Rust bundle and the production EVM runtime do not have an end-to-end certificate.**

This status covers the checked compiler on `formal/baseline` and the two-leaf public test setup. The [source comparison](IVC-SOLIDITY-DIFF.md) records the historical production-key run.

## Which contract is covered?

| Artifact | Evidence | Limit |
| --- | --- | --- |
| [Historical three-file Rust dump](../../proofs/solidity-verifier/target/ivc-keccak-solidity-dump/) | The original Lean renderer reproduced these files byte for byte. [IvcArtifactIdentity.identical](../scripts/ivc_inputs/ArtifactIdentity.lean#L22) proves the tracked conformance snapshot equals the historical dump. | File identity establishes no verifier semantics by itself. The checked renderer changes [ten blocks](IVC-SOLIDITY-DIFF.md#every-source-difference), including validation and arithmetic. |
| Checked build regenerated with the historical production key, transcript prefix `39e6dda9` | Native checks matched the production setup digest, basis aggregates and pairing. Lean regenerated the source using these aggregates. The compiled evaluator was used to update the pin and the bundle deployed in a local EVM. | The concrete setup and exact production files still need a Lean proof linking them to the checked build. No matching historical-key proof calldata was available for that replay. |
| [Two-leaf IVC test key](../Midfall/Compiler/Coverage/Vm/TwoLeafSystem.lean#L44), transcript prefix `6fef609b` | Lean proves matching public test setups, checked builds, receipts, initialization and opposite source verdicts on each of four targets. | This setup has a public test scalar. The external source witness uses [one byte](../Midfall/Compiler/WidenedWitness/Replay.lean#L28) for runtime length and hash. It executes the generated evaluator source. |
| [Alternative 34-point validation](../Midfall/Compiler/PointCheck/BatchCertificate.lean#L35) | The two modeled Yul blocks make the same validation decision. With matching layout and deterministic external gas, successful states agree after copying the key. | A local proof about one block. The candidate still needs integration and a checked receipt for the resulting whole source. |

## The main statements

1. [Decider.certified_compiler and check_exact](../Midfall/Compiler/Decider/Certificate.lean#L92) bind a successful generation to a correct build. The checker accepts exactly the files of the unique corresponding build. [Correct and SourceAPI](../Midfall/Compiler/Decider/Certificate.lean#L44) cover the key data, constructor, source parser, permissions, placement, evaluator and installed call interface.
2. [Decider.check_files](../Midfall/Compiler/Decider/Certificate.lean#L110) proves that a compressed proof and public input of the configured arity pass the Lean verifier if and only if encoding succeeds and the resulting source call accepts. Conversely, every accepted raw verifier call comes from such an encoding. Caller-supplied bytes are covered independently of whether the caller used the encoder.
3. [Execution](../Midfall/Compiler/Decider/Execution.lean#L39) and [Exact](../Midfall/Compiler/Observation.lean#L41) give a unique terminal observation. [Success](../Midfall/Compiler/Dispatch.lean#L129) returns the 32-byte ABI encoding of true. Failure reverts or halts without committing changes. Both preserve the modeled world. Dispatch includes [getters, malformed calls and calls with value](../Midfall/Compiler/Decider/Calls.lean#L75) below the [2³⁶-byte bound](../Midfall/Compiler/RuntimeGoal.lean#L37). The acceptance equivalence uses the zero-value verifier entry. Exact rejection payloads are a separate claim.
4. [Decider.verify](../Midfall/Compiler/Decider/Native.lean#L36) prepares the compressed proof, requires complete consumption, decodes the carried accumulator and checks one batched pairing. [Decider.plain](../Midfall/Compiler/Decider/Native.lean#L66) recovers `verifyNative` when the accumulator is absent. For IVC, [Production.joint_start](../Midfall/Compiler/Production/Batch.lean#L90) relates the modeled outer and carried checks to source acceptance under shared setup. Both separate checks passing implies acceptance. The converse allows the named `AlphaCollision` case. [Shared.at_most_one](../Midfall/Compiler/Production/Batch.lean#L60) bounds the exception to at most one scalar for fixed prepared inputs. This gives no probability bound or proof about a Rust executable.
5. [Coverage.widenedCoverage](../Midfall/Compiler/Coverage/SyntaxStageDelivery.lean#L88) proves generation and receipt issuance within a computable budget for inputs satisfying `Advertised` and `Rotation.Fits`. [Agreement.widened](../Midfall/Compiler/Coverage/SyntaxStageAgreementWide.lean#L81) proves identical proof encoding and acceptance for two such targets of the same request at compatible sites. This result compares checked builds. It cannot certify the historical renderer.

## Concrete public-test witnesses

* [TwoLeaf.closed_pair](../Midfall/Compiler/Coverage/Vm/TwoLeafJoint.lean#L40) establishes the k = 19 and k = 20 setup relationship, both checks and a positive pairing result for the [seeded basis](../Midfall/Compiler/Coverage/Vm/TwoLeafSetup.lean#L24).
* [TwoLeaf.outer](../Midfall/Compiler/Coverage/SyntaxTwoLeafVerdict.lean#L34) establishes that both outer proofs pass. The carried openings give opposite [pairing answers](../Midfall/Compiler/Coverage/SyntaxTwoLeafPairChecks.lean#L48), and [TwoLeaf.verdict](../Midfall/Compiler/Coverage/SyntaxTwoLeafVerdict.lean#L48) shows that the batched decider accepts only the positive sample.
* [TwoLeaf.wideClosed](../Midfall/Compiler/Coverage/SyntaxTwoLeafWitness.lean#L33) gives a checked build and [Replay](../Midfall/Compiler/WidenedWitness/Replay.lean#L89) for inline QVM, external pinned QVM, Direct and default optimized Direct. Each replay includes the general execution theorem and two concrete calls on the same initialized build. [TwoLeaf.pinnedClosed](../Midfall/Compiler/Coverage/SyntaxTwoLeafPinned.lean#L32) also proves invocation of the generated evaluator on the positive call. [Wide.twoClosed](../Midfall/Compiler/Coverage/Vm/WideF2.lean#L50) connects these builds to the widened verifier hypotheses and nontrivial carried points.
* [TwoLeaf.Outer.request and Outer.path](../Midfall/Compiler/Coverage/SyntaxTwoLeafRoute.lean#L35) use the [execution trace](../Midfall/Compiler/Coverage/Vm/WideTrace.lean#L46) and [request equality](../Midfall/Compiler/Coverage/Vm/WideTrace.lean#L82) to show that both test calls reach the final pairing with exactly the [recorded input bytes](../Midfall/Compiler/Coverage/SyntaxTwoLeafChallenge.lean#L69). The [challenge calculation](../Midfall/Compiler/Coverage/SyntaxTwoLeafChallenge.lean#L29) also matches the recorded digest and scalar. For the pinned build, [PinnedRun.both](../Midfall/Compiler/Coverage/SyntaxTwoLeafRoute.lean#L47) shows that both calls consume the generated evaluator’s response.

## Assumptions and boundaries

| Area | Precise condition |
| --- | --- |
| Generation | The exact files pass the checker, or generation can be derived under the [circuit restrictions](../Midfall/Compiler/Coverage/Key.lean#L47), [setup, suffix and target rules](../Midfall/Compiler/Coverage/Domain.lean#L68) and [extra bounds](../Midfall/Compiler/Coverage/Rotation/Envelope.lean#L29). These include `instances + 8200 ≤ 2^31`, a multi-site opening and [separation of distinct rotations modulo the domain size](../Midfall/Compiler/Coverage/Rotation/Profile.lean#L32). IVC uses the [12-word point-and-scalar suffix](../Midfall/Compiler/Decider/Profile.lean#L57). External placement is supported for QVM only. |
| Mathematical backend | The abstract theorem uses prime-order groups, an admissible pairing, [codec, precompile and gas laws](../Midfall/Compiler/Public/Semantics.lean#L26) and availability of gas samples on external calls. [Backend.model](../Midfall/Compiler/Backend/Laws.lean#L4) supplies a mathematical model with unmetered gas. It does not verify a client’s BLS implementation or actual gas forwarding. |
| Setup | [Coherent](../Midfall/Compiler/Public/Setup.lean#L92) gives algebraic consistency. The production route needs an exact [receipt](../Midfall/Compiler/Delivery/Receipt.lean#L40) and either a [mathematical pairing result](../Midfall/Compiler/Production/Delivery.lean#L101) or a [faithful report](../Midfall/Compiler/Production/Report.lean#L37) with correct operation, actual response and representable G2 point. The joint theorem also checks the leaf request. Ceremony provenance and secrecy are external. |
| Installation | The constructor path requires zero value, a 160-bit key address, [a suitable evaluator site](../Midfall/Compiler/Decider/Site.lean#L39) and the expected runtime length and hash. The evaluator address must be distinct from the key and relevant precompiles. [Source calls](../Midfall/Compiler/Decider/Context.lean#L34) interpret the supplied third file. A hash and length match alone says nothing about whether the runtime implements that source. |

## Remaining work by desired claim

1. **Production source certificate.** Fix the exact key, configuration, target and source files. Bind the real leaf and decider setup evidence, the evaluator pin and the receipt to that build. Discharge the production premises or publish which external facts remain trusted.
2. **Historical Rust equivalence.** Prove acceptance agreement across the differing blocks for the preserved files, or align the emitter and certify a new bundle. A new bundle does not retroactively certify the old one. The existing [pairwise source transfer](../Midfall/Compiler/Parity/Transfer.lean#L83) requires matching parsed sources.
3. **Deployed EVM correctness.** Establish a semantics-preserving link through solc, linking, immutables, actual installed bytecode and the chain’s precompiles and resources. These steps lie outside the current source theorem.
4. **Protocol and application correctness.** Separate arguments are required for cryptographic soundness, the intended IVC state transition, key generation for that circuit, and application binding of the public inputs. Agreement with a reference verifier alone establishes none of these claims.

## Verification checks

Lean 4.35.0 rechecked the referenced coverage, test and point-validation modules with cached dependencies. The 15 selected theorems passed `#assert_axioms` with only `propext`, `Classical.choice` and `Quot.sound` allowed and no native proof axioms. The two file-identity statements passed with no axioms. This was a targeted check, with no clean rebuild of the entire project.

To check these modules and the file comparison from the repository root, run

```sh
cd formal
lake build Midfall.Compiler.Coverage.SyntaxStageAgreementWide \
  Midfall.Compiler.Coverage.SyntaxTwoLeafRoute \
  Midfall.Compiler.Coverage.Vm.TwoLeafJoint \
  Midfall.Compiler.PointCheck.BatchCertificate
lake env lean scripts/ivc_inputs/ArtifactIdentity.lean
```
