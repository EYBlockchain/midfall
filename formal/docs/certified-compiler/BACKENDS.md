# GitHub research and backend decision

**For existing `solc` deployments, build a verified translation validator.**
The Lean compilers reviewed here prove properties of the bytes they
themselves produce. For new deployments where the bytecode may change,
prototype `powdr-labs/yul-compiler` on Direct first. Keep QVM in scope
and require a deployability check per build. The choice between Direct
and QVM is independent of the choice of EVM compiler.

## What worked locally

I built [`yul-compiler` at `330923e`](https://github.com/powdr-labs/yul-compiler/tree/330923e0be35fc02c6cdb325e737003bb79230a8)
with its pinned Lean 4.33.0. Its [axiom checks](https://github.com/powdr-labs/yul-compiler/blob/330923e0be35fc02c6cdb325e737003bb79230a8/Checks.lean)
passed. The [replay instructions](README.md) use the two Rust-generated
Poseidon verifiers on this branch with the *same* ceremony-SRS proof.
I passed `solc`'s `ir` and `irOptimized` Yul objects to `yulc` separately.

| Input | Pinned `solc` runtime | `yulc` on `ir` | `yulc` on `irOptimized`, creation → runtime |
|---|---:|---|---|
| QVM verifier | 13,175 B | Parsed, compilation refused | 34,953 → 32,702 B. Osaka code deposit refused. |
| Direct verifier | 12,049 B | Parsed, compilation refused | 22,266 → 20,015 B. Osaka deployment, proof and rejection tests passed. |
| QVM VK | 4,577 B | 3,522 B creation | 3,490 → 4,577 B. Constructor returned identical VK bytes. |
| Direct VK | 4,737 B | 3,739 B creation | 3,707 → 4,737 B. Constructor returned identical VK bytes. |

The two CLI modes (`classic` and `auto`) gave the same sizes and
acceptance decisions in this experiment. The runtime measurements
use `classic`. Creation sizes exclude the appended verifier constructor
argument. The QVM result exceeded [EIP-170](https://eips.ethereum.org/EIPS/eip-170)
by 8,126 bytes. The standalone printed Lean QVM body with a concrete
dummy VK address parsed but both compiler modes refused it. The CLI
reported unsupported features without identifying a unique cause.
These results are specific to these artifacts and tools.

Two consequences matter. First, the successful Direct path starts **after**
Solidity compilation and optimization to IR. A proof from the generator
to that IR is still required. Second, these replays use EthereumJS.
An upstream theorem checking in Lean and the resulting binary passing a
test do not together instantiate that theorem on the tested artifact.

## How to integrate the closest Lean stack

1. **Source semantics.** The [vendored fork](../../vendor/yul-semantics)
   is based on [`yul-semantics` at `c9914c1`](https://github.com/powdr-labs/yul-semantics/tree/c9914c13df47efe026376723acd632bc33bc16e3),
   also the [compiler's dependency](https://github.com/powdr-labs/yul-compiler/blob/330923e0be35fc02c6cdb325e737003bb79230a8/lakefile.toml).
   Comparing the `YulSemantics/` trees found differences in `EVMOp.lean`
   and `EVMExec.lean`, including the local `memoryguard` and `setimmutable`
   support. Align both projects on a single toolchain and semantics,
   recheck them, or prove a fragment embedding covering the exact builtins.
   For objects handle immutable layout explicitly. Relate
   [`Bridge.RunCommitted`](../../Midfall/Yul/Bridge.lean) to the raw Yul
   run and rollback. The upstream [Fibonacci example](https://github.com/powdr-labs/yul-semantics/blob/c9914c13df47efe026376723acd632bc33bc16e3/YulSemantics/FibExample.lean)
   illustrates how to prove a loop.
2. **Compiler theorem.** [`compile_correct`](https://github.com/powdr-labs/yul-compiler/blob/330923e0be35fc02c6cdb325e737003bb79230a8/YulEvmCompiler/Correctness.lean#L71-L102)
   assumes successful compilation, matching immutable values, a Yul
   derivation and realized external effects. It gives a gas threshold and
   a matching EVM execution from related initial states with enough gas.
   [`FrameOK`](https://github.com/powdr-labs/yul-compiler/blob/330923e0be35fc02c6cdb325e737003bb79230a8/YulEvmCompiler/StateRel.lean#L1240-L1251)
   requires Osaka and an empty call stack. Generalize or justify the
   latter for contract-to-contract use. Check the [object theorem](https://github.com/powdr-labs/yul-compiler/blob/330923e0be35fc02c6cdb325e737003bb79230a8/YulEvmCompiler/ObjectCompile.lean#L1059)
   and [payload theorem](https://github.com/powdr-labs/yul-compiler/blob/330923e0be35fc02c6cdb325e737003bb79230a8/YulEvmCompiler/Correctness.lean#L185)
   for creation code. Pin the exact successful sequence of passes.
   [The CLI](https://github.com/powdr-labs/yul-compiler/blob/330923e0be35fc02c6cdb325e737003bb79230a8/YulParser/Compile.lean#L423)
   can normalize, optimize and retry different lowering paths. An
   application of the simple block theorem alone does not cover that pipeline.
3. **Externally visible behavior.** Prove [`ExternalsRealized`](https://github.com/powdr-labs/yul-compiler/blob/330923e0be35fc02c6cdb325e737003bb79230a8/YulEvmCompiler/LowerDefs.lean#L483)
   for the selected model. [`CallsRealized`](https://github.com/powdr-labs/yul-compiler/blob/330923e0be35fc02c6cdb325e737003bb79230a8/YulEvmCompiler/LowerDefs.lean#L334-L348)
   requires actual traces for every allowed response in matching states.
   Restrict the relation to justified calls, prove the generated program
   uses that relation, and account for forwarded gas and failure.
   For sufficiently funded states combine forward simulation, totality
   and [step determinism](https://github.com/powdr-labs/evm-semantics/blob/2f8714d6ba960a3de67720019b54513f5bc1a2e3/EvmSemantics/EVM/StepDeterminism.lean#L397)
   with terminal uniqueness, or prove a backward simulation. Add a
   separate safety proof for resource failure and a feasible gas bound.

### EIP-2537 is a blocking compatibility check

At [`evm-semantics` revision `2f8714d`](https://github.com/powdr-labs/evm-semantics/tree/2f8714d6ba960a3de67720019b54513f5bc1a2e3)
there is real [pairing arithmetic](https://github.com/powdr-labs/evm-semantics/blob/2f8714d6ba960a3de67720019b54513f5bc1a2e3/EvmSemantics/Crypto/Bls12381/Pairing.lean).
The [MSM implementation](https://github.com/powdr-labs/evm-semantics/blob/2f8714d6ba960a3de67720019b54513f5bc1a2e3/EvmSemantics/Crypto/Bls12381/G1Msm.lean#L53-L66)
uses the [addition decoder](https://github.com/powdr-labs/evm-semantics/blob/2f8714d6ba960a3de67720019b54513f5bc1a2e3/EvmSemantics/Crypto/Bls12381/G1Add.lean#L33-L38).
It checks curve membership but omits the required subgroup test.
[PairingCheck](https://github.com/powdr-labs/evm-semantics/blob/2f8714d6ba960a3de67720019b54513f5bc1a2e3/EvmSemantics/Crypto/Bls12381/PairingCheck.lean#L29-L37)
documents the same limitation.

I ran the existing [Midfall MSM known-answer test](../../Midfall/Yul/Externals.lean#L1163)
through both Lean models. Midfall returned `false` for validity. Upstream
`runBlsG1Msm` returned `.success` on the identical 160 bytes with the
constructor's stipend. The [actual constructor](../../../proofs/solidity-verifier/target/poseidon-fixture-dump/Halo2Verifier.sol#L444-L458)
requires that call to fail. Assuming that every input belongs to the
subgroup would exclude this intended execution.

Resolve this before claiming deployability in that model. Refine or
replace the precompile semantics, preserve the distinction between
addition and MSM, recheck compiler dependencies and prove the
[Midfall external laws](../../Midfall/Yul/Externals.lean) for the resulting
implementation. Use [EIP-2537](https://eips.ethereum.org/EIPS/eip-2537#subgroup-checks)
and the [Ethereum execution-spec tests](https://github.com/ethereum/execution-specs/blob/c6b189512483884d9cf10faef40bd186703a0803/tests/prague/eip2537_bls_12_381_precompiles/test_bls12_g1msm.py)
for conformance. This finding concerns the formal model at this revision.

## Other relevant work

| Project | Reuse | Boundary |
|---|---|---|
| [CompCert allocation validator](https://github.com/AbsInt/CompCert/blob/71262a2fb1b7e6c586cdb8cb084467d48ebced1d/backend/Allocation.v) and [soundness proof](https://github.com/AbsInt/CompCert/blob/71262a2fb1b7e6c586cdb8cb084467d48ebced1d/backend/Allocproof.v) | Model for separating an untrusted search pass from a checked correspondence and a single soundness theorem. Apply to quotient schedules and the `solc` validator. | Rocq design example. No Solidity library. |
| [Paradigm Solidus](https://github.com/paradigmxyz/solidus/blob/32c7cdbc0b466bdb13ce6eeabe5add8c49f356e2/PRODUCTION_ASSUMPTIONS.md) | Study exact raw `irOptimizedAst` ingestion, finite-prefix preservation, gasful frame refinements and constructor suffix handling. | Different semantics and Lean 4.28. Its production entry starts at selected IR and emits its own code. Inspect the premises of the specific gasful theorem. |
| [Verity](https://github.com/lfglabs-dev/verity/blob/69898dbaa0a4dd56998f8bf1d3af210082acce65/README.md) | Example of a typed contract DSL, staged preservation and explicit trust documents. | Lean 4.36 and a different frontend. Its pinned `solc` stage remains trusted at this revision. |
| [ArkLib](https://github.com/Verified-zkEVM/ArkLib/tree/d023c5d31d7611ad772588b2da3286a7f3f0628b) | Useful for protocol reasoning. Midfall already has an [import probe](../../Midfall/Probe/ArkLibProbe.lean). | A proof about KZG or a proof system alone cannot connect a generator's emitted bytes to the verifier. |

For the current certificates, incorporate libraries only behind named
adapters with checked theorems and record all upstream revisions. Never
infer correspondence from similarly named definitions in two projects.
