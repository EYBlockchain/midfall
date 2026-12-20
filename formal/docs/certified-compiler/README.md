# Evidence for the certified compiler plan

[Plan](../CERTIFIED-COMPILER.md) · [Specification](SPEC.md) ·
[QVM and Direct](QUOTIENTS.md) · [Backend research](BACKENDS.md)

[Execution plan](EXECUTION.md) · [Progress](PROGRESS.md)

[PLAN-V3 M9](IVC.md) is required for release. The
[production IVC export](../../fixtures/conformance/ivc/build.json)
provides the F2 input and source baseline. The [seeded F2 gate](IVC.md#i1-independent-f2-inputs)
requires a newly generated two-leaf proof and a shared setup. The base
experiments below cannot establish IVC acceptance or evaluator correctness.

Release also requires [Rust and Lean source parity](SPEC.md#10-rust-and-lean-source-parity)
for QVM and Direct. The experiments below predate this requirement.
Use [P0–P4](EXECUTION.md#rust-and-lean-parity-work) to compare freshly
generated verifier and VK files under identical inputs and both repaired
emitters. Separate setups and successful replays cannot establish parity.

The original review used `formal/baseline` at `e4a2f045`. The proofs now live
in [the compiler library](../../Midfall/Compiler) and run as part of
`scripts/verify.sh`. Its [compiler audit](../../scripts/CompilerAudit.lean)
checks exported theorem dependencies separately from the legacy roots.
The executable demonstrations are tests. The [proof register](PROGRESS.md)
tracks the current scope, the three changes in the checked emitter and
the remaining end-to-end obligations.

## What Lean checked

| File | Result | Remaining assumptions or limitations |
|---|---|---|
| [VmCompile.lean](../../Midfall/Compiler/VmCompile.lean) | `Vm.compile_ok` combines QVM generation with the schedule, native shape and final key-image segment checks. | [Execution](../../Midfall/Compiler/VmExecution/Certificate.lean) also checks the emitted interpreter and family callbacks given their live memory. |
| [DirectCompile.lean](../../Midfall/Compiler/DirectCompile.lean) | `Direct.compile_iff` certifies the separate literal Direct builder, its generated model and VK table. [DirectPrefix](../../Midfall/Compiler/DirectPrefix.lean) proves big-step Yul execution of typed gate stores on ready memory. | Structured family execution, shell, crypto and deployed code remain open. |
| [Compile.lean](../../Midfall/Compiler/Compile.lean) | `compileVm_ok` needs only success of the QVM compiler. It derives provenance, profile, bounds, V3 validity and wire facts. `checkVmFiles_iff` and `reject_other_files` bind both byte strings. | Scope is checked generation. Solidity semantics and EVM execution remain separate. |
| [Input.lean](../../Midfall/Compiler/Input.lean) and [Validation.lean](../../Midfall/Compiler/Validation.lean) | Exact checks of key well-formedness, point readability, root order, parameters and VK payload. | Mathematical interpretation of the supplied crypto and codec operations requires separate laws. |
| [CheckedGenerator.lean](../../Midfall/Compiler/CheckedGenerator.lean) | `generateChecked_sound` proves a successful checked QVM build recovers the original output and `ValidV3`. `emitChecked_sound` binds the exact pair of UTF-8 renders to that output. | Requires `InputProfile`, including field, domain and universal point-encoding laws. This partial compiler may reject additional cases. The source binding gives no semantics to Solidity. |
| [CheckedGenerator.lean](../../Midfall/Compiler/CheckedGenerator.lean) | `v3_excludes_direct` proves every V3-valid model omits Direct. `honest_observations` gives existence, acceptance iff and noncommitting rejection for the honest modeled body. | The latter assumes `LoweringEquivalenceV3`, deployment, entry, codec, precompile and side conditions. It does not use the admitted proof of lowering. |
| [Transport.lean](../../Midfall/Compiler/Transport.lean) | On successful encoding, `native_iff_leanAccepts_of_encoded` proves equivalence to the strict calldata predicate. `transport_iff_acceptedWire` reduces full transport to wire decodability of accepted native proofs. `acceptedWire_of_schedule` supplies a sufficient criterion restricted to accepted proofs. | Five wire facts and codec laws. `wireFacts_of_validV3` discharges the former for V3. `same_calls` needs equality of logical inputs and layout between the modes. Neither planner's runtime read schedule is assumed proved. |
| [Transport.lean](../../Midfall/Compiler/Transport.lean) | `raw_iff_exists_native` proves that every accepted raw ABI input is the exact encoding of some accepted native proof and public inputs, and conversely. | Needs the five wire facts and `G1CodecLawsV3`, including the compressed encoder-first law. This applies to `LeanAccepts`. Connecting a deployed call to that predicate is still a backend goal. |
| [QuotientFold.lean](../../Midfall/Compiler/QuotientFold.lean) | `same_bucket` relates the port's grouped reverse fold, a checked Direct site permutation and projected dense/sparse QVM folds in the BLS scalar ring. Four small cases exercise the site checker. | Requires correctly evaluated rows and the stated schedule. Exact order of power-table creation, expressions, memory accesses and execution of emitted Yul need further proofs. |

[RuntimeGoal.lean](../../Midfall/Compiler/RuntimeGoal.lean) specifies the target relation for one
deployed world. `Runtime.native_funded_iff`, `Runtime.success_has_native_preimage`
and `Runtime.two_modes` prove the end-user corollaries **conditional on**
the stated hypotheses, including the named backend obligations.
A concrete EVM, linkage to the emitted artifacts, raw-call safety,
totality, feasible gas bounds and funded completeness still need proofs.

The baseline `bash scripts/verify.sh --quick` passed. Its current
`#assert_axioms` permits `sorryAx` for unfinished roots. Counting
distinct dependencies via `#cone_sorries` gave the following results.

| Existing theorem | Admitted dependencies at the original baseline |
|---|---:|
| `Generator.Certified.generator_certified` | 17 (16 in `Generator.Certified` and `Lowering.feToU256_frToRepr`) |
| `LoweringV3.lowering_correct` | 13 |
| `LoweringV3.end_to_end_of_lowering_correct` | 13, plus its explicit hypotheses including `PrepareLogSlots` |
| `Generator.Certified.generator_correct_V3` | 30 |

I also checked the axiom closures of [`IRCheck.irCheck_sound`](../../Midfall/Yul/IRCheck.lean#L579)
and [three dispatcher rejection proofs](../../Midfall/Yul/ShellModel.lean#L710).
All four use only allowed axioms. `IRCheck.artifactGates_ok` evaluated
to `true`, which includes an **expected mismatch** for the historical
dispatcher. The soundness theorem needs a positive literal runtime match.

The [scalar conversion](../../Midfall/Lowering/VkDigest.lean) is now
proved. This removes one admission from each original generator root.
The new compiler uses explicit checks of the count and VM stack
bounds, actual payload, environment, program, gas-call and gas-free scans,
exit discipline, program fit and the no-writer scan. Scan fuel is not EVM gas.

## Reproduce the Lean checks and the local replay

Run from `formal/` with the pinned Lean 4.35 toolchain available. Build
the library and dependencies once with `bash scripts/verify.sh --quick`.
The commands below are for a POSIX-like shell with Lean, Lake, Node and
npm. For the replay put the native `solc 0.8.30+commit.73712a01` on PATH
or set `SOLC` to its absolute path. This run used Node 26.13.1 and npm
11.20.0. Nothing is deployed to a network. Packages, Lean outputs and
generated artifacts go to a fresh temporary directory.

```bash
set -eu
work=$(mktemp -d)
echo "Scratch directory $work"
src=docs/certified-compiler
lake env lean -DautoImplicit=false scripts/CompilerAudit.lean
cat > "$work/Audit.lean" <<'LEAN'
import Midfall.LoweringV3.FinalClaims
import Midfall.Yul.IRCheck
#cone_sorries Midfall.Generator.Certified.generator_certified
#cone_sorries Midfall.LoweringV3.lowering_correct
#cone_sorries Midfall.LoweringV3.end_to_end_of_lowering_correct
#cone_sorries Midfall.Generator.Certified.generator_correct_V3
#print axioms Midfall.Generator.Certified.generator_correct_V3
#print axioms Midfall.Yul.IRCheck.irCheck_sound
#print axioms Midfall.Yul.ShellModel.wrong_selector_reverts
#print axioms Midfall.Yul.ShellModel.nonzero_callvalue_reverts
#print axioms Midfall.Yul.ShellModel.truncated_bytes_reverts
#eval Midfall.Yul.IRCheck.artifactGates_ok
LEAN
lake env lean "$work/Audit.lean"
lake env lean -DautoImplicit=false --run "$src/Poseidon.lean" "$work/test-srs"
npm install --prefix "$work" --no-fund --no-audit --ignore-scripts --save-exact \
  @ethereumjs/evm@10.1.3 @ethereumjs/common@10.1.3 @ethereumjs/util@10.1.2 @noble/hashes@2.0.1
cp "$src/replay.mjs" "$work/"
node "$work/replay.mjs" "$work/test-srs"
```

Stop after `CompilerAudit.lean` to run only the new kernel checks. The audit reports
baseline dependencies. [`Poseidon.lean`](Poseidon.lean) uses the
**public test setup only**, reconstructing the 64 Lagrange-basis G1
points with `Lᵢ(s) = (sⁿ−1)ωⁱ / (n(s−ωⁱ))`. It runs [`Solidity.stampPair`](../../Midfall/Compiler/Stamp.lean)
with fuel 20,000, writing the checked QVM and literal Direct outputs
into the root and `direct/` subdirectory respectively. It observes that the program scan fails with
zero fuel and writes the files into a directory that must not already
exist. It fixes the illustrative build feature string to
`truncated-challenges`, with no build-ID override or source substitution.
The example tests successful computation. It checks the actual finite profile at runtime. It does not
produce a kernel proof of the concrete successful run. Never deploy these test artifacts for production.

The Lean demo uses [`NativeReplay`](../../Midfall/Instances/NativeReplay.lean)
and [`pairingC`](../../Midfall/Instances/PairingByConstruction.lean).
This uses the known scalar and an exponent model for G2, with the G1
group again as the target group. The EVM uses BLS precompiles.
Agreement on this example is not a proof of actual pairing refinement.
In particular the demo makes no claim that the test key is the ceremony key.
For a replay of just the two tracked ceremony builds, omit the final
`"$work/test-srs"` argument when invoking [`replay.mjs`](replay.mjs).

## Results

[`replay.mjs`](replay.mjs) compiles each file separately via Standard
JSON with `viaIR`, optimizer enabled, 200 runs, target `cancun`,
`metadata.bytecodeHash = "none"` and `metadata.appendCBOR = false`.
It then uses local EthereumJS creation and static calls on **Prague and
Osaka**. The execution fork supplies the BLS precompiles. The compilation
target alone does not select the execution fork.

| Poseidon artifact pair | VK creation → deposited bytes | Verifier creation → linked bytes | Accepted input |
|---|---:|---:|---|
| [Tracked QVM](../../../proofs/solidity-verifier/target/poseidon-fixture-dump/Halo2Verifier.sol) | 3,485 → 4,577 | 15,032 → 13,175 | [Ceremony proof](../../fixtures/conformance/poseidon/proof.bin) |
| [Tracked Direct](../../../proofs/solidity-verifier/target/poseidon-fixture-dump/Halo2Verifier.direct.sol) | 3,702 → 4,737 | 13,906 → 12,049 | Same ceremony proof |
| Fresh Lean QVM | 3,485 → 4,577 | 15,214 → 13,357 | [Test-SRS proof](../../fixtures/conformance/poseidon-testsrs/proof.bin) |
| Fresh Lean Direct | 3,702 → 4,737 | 17,893 → 16,036 | Same test-SRS proof |

- For both bundles the proof is 2,640 bytes compressed. The 72 trace
  reads reconstruct a 4,320-byte repacked proof and 4,484-byte calldata
  with one public input. The Lean encoder's bytes matched the
  [test calldata](../../fixtures/conformance/poseidon-testsrs/calldata.bin)
  exactly. The ceremony calldata uses the trace's absorbed bytes.
- The nominal `solc` VK runtime was three bytes in each case. The key
  constructor actually returned the `0xfe`-prefixed payload. The script
  checks the deployed code against the constructor return, the tracked
  code hash or fresh Lean payload, and the verifier's actual deployed
  code against the template patched at the two 32-byte immutable offsets
  (83 and 293 in these builds). It queries both public getters.
- On both forks each matching proof returned precisely the 32-byte word 1.
  The other setup's proof, a changed public input, a trailing byte and
  empty calldata reverted. Each ceremony verifier's constructor also
  refused the other quotient mode's VK. Both Lean test-SRS verifiers accepted
  their own proof and rejected the changed input. Different modes and setups
  have distinct file digests and linked code hashes, printed on each run.
- Running `.lake/build/bin/midfall-conformance fixtures/conformance/poseidon`
  and the corresponding `poseidon-testsrs` command checked 327 trace
  values per bundle. The separate legacy `rust_trace.json` comparison
  is shape-only. Trace replay alone is not `verifyNative`.

## Optional alternative backend

Use the same shell and `work` as above. These commands assume elan selects
the toolchain by directory. Keep this checkout separate from Midfall.

```bash
git clone https://github.com/powdr-labs/yul-compiler.git "$work/yul-compiler"
(
  cd "$work/yul-compiler"
  git checkout --detach 330923e0be35fc02c6cdb325e737003bb79230a8
  lake exe cache get
  lake build yulc YulEvmCompiler.ContractCorrectness YulEvmCompiler.ObjectCompile \
    YulEvmCompiler.Optimizer.Implementation.Normalization.NormalizeNormalForm YulParser
  lake env lean Checks.lean
)
YULC="$work/yul-compiler/.lake/build/bin/yulc" node "$work/replay.mjs" "$work/test-srs"
```

This adds the [backend measurements](BACKENDS.md) using `solc`'s
unoptimized and optimized objects and the printed Lean QVM body.
For the size test the script reads the constructor result, then runs
ordinary EVM creation including code deposit. No size limit is disabled.
To repeat the separate precompile compatibility check, from `formal/`
export Midfall's existing fixture, then execute the upstream model in
its own checkout.

```bash
cat > "$work/ExportTest.lean" <<'LEAN'
import Midfall.Yul.Externals
open Midfall.Yul
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "missing KAT output")
  let kat := g1MsmFrame [(bytesOfWords katOffSubgroupWords, bytesNatBE 1 frBytes)]
  IO.println s!"Midfall. KAT length {kat.size}, accepts {g1MsmValidInput kat}"
  IO.FS.writeBinFile path kat
LEAN
lake env lean --run "$work/ExportTest.lean" "$work/kat.bin"
cat > "$work/ReadTest.lean" <<'LEAN'
import EvmSemantics.EVM.Precompile
open EvmSemantics.EVM.Precompile
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "missing KAT input")
  let kat ← IO.FS.readBinFile path
  let accepts := match runBlsG1Msm kat 200000 with
    | .success _ _ => true
    | .outOfGas => false
  IO.println s!"EvmSemantics. KAT length {kat.size}, accepts {accepts}"
LEAN
(cd "$work/yul-compiler" && lake env lean --run "$work/ReadTest.lean" "$work/kat.bin")
```
