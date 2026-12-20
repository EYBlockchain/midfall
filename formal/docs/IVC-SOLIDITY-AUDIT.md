# Midfall IVC Solidity audit

**Functional correctness, compatibility and gas** · Rust export at `e4a2f045` and the local Lean compiler working tree · 10 source changes · 2 public test cases

## Decision

**V3 accounts for most of the extra gas.** Its 34 point checks consumed 408,000 gas in precompiles alone. That is **96.98% of the 420,701 increase** on both test transactions. The original Lean renderer exactly reproduces the historical Rust files. The cost comes from the Solidity emitted by the checked compiler. Lean itself does not run on the EVM.

**Keep the validation while resolving source parity.** The documented differences V3, V5 and V7 concern how the generators implement the native verifier. The two measured transactions gave matching decisions. The historical key had no matching proof calldata available. No incorrect final decision was demonstrated, and universal acceptance equivalence remains open.

The ranking below orders engineering work using the existing [source comparison](IVC-SOLIDITY-DIFF.md), the [project’s stated parity work](certified-compiler/EXECUTION.md#L215) and the replay. It covers functional conformance, interface behavior and measured expense. It assigns no vulnerability severity or exploitability rating.

## Ranked findings

| Priority | Finding | Evidence and impact | Completion criterion |
| --- | --- | --- | --- |
| 1 | Incomplete agreement with the native verifier, V3 / V5 / V7 | Confirmed differences in the recorded source. The historical renderer lacks V3’s explicit raw point validation and V7’s explicit lookup denominator checks. V5 handles domain points differently. Their effect on the final verdict for all inputs remains unresolved. | Align the historical generator with the native reference and check regenerated files, or prove that the two paths agree on acceptance. |
| 2 | Typed error documentation disagrees with checked code, V3 / V7 | The public API promises a typed error on every rejection. The new guards use empty reverts. A caller cannot decode a selector from empty data. Neither replay exercised those early exits. | Make the emitter and documented interface agree, then test the promised error behavior separately from the acceptance result. |
| 3 | Higher transaction cost, principally V3 | Confirmed for two test-key transactions. The valid case rose 32.75%. The checked source proof assumes sufficient resources. | Record a gas budget and benchmark a matching historical-key fixture before making a production cost claim. Preserve the reference checks when evaluating optimizations. |
| 4 | Incorrect output pointer documentation, E1 | The legacy comment says `0x80`. Both versions set the constant to `0x1000`. The checked comment already uses the constant name. | Bring the original template comment into agreement with the constant. |

### Disposition of all ten differences

The labels refer to the [exact line table](ivc-solidity-diff.csv). V denotes the verifier and E denotes its external quotient evaluator. The verifying key matched byte for byte.

| ID | Classification | Evidence |
| --- | --- | --- |
| V1 | Expected dependency update | The new evaluator is 15,670 bytes instead of 9,656. Each matching pair deployed locally. Cross-pairing the evaluators produced the expected constructor revert. |
| V2 | Expected metadata difference | The feature tag explains the getter difference. A control build with the full Cargo tag restored the old ID while source differences remained. |
| V3 | Reference conformance and cost | The checked path validates all 34 raw G1 encodings before loading the key. Its validation calls dominate measured overhead. |
| V4 | Editorial | Only the Lagrange helper comment changed. |
| V5 | Reference conformance | At a domain point, historical code attempts inversion and rejects a zero denominator. Checked code skips inversion and uses Lean’s zero weights. This establishes a difference within the computation. |
| V6 | Editorial | The comment now describes the domain-point behavior. |
| V7 | Reference conformance | Five checks implement the native lookup denominator failure behavior before the numerator calculation. |
| E1 | Documentation defect | The checked comment corrects the legacy pointer description. |
| E2 | Added guard | The checked evaluator compares its output address with the free-memory pointer. |
| E3 | Added guard | The checked evaluator compares 144 program words with generated constants. The full evaluator change, including E2, cost 3,628 extra gas per observed call. |

The [project record](certified-compiler/PROGRESS.md#L166) identifies V3, V5 and V7 as intentional changes. See the [weight convention](../Midfall/Compiler/Weights/Source.lean#L23), [lookup guard emission](../Midfall/Compiler/DirectFamilies/Guard.lean#L40), [typed-error promise](../fixtures/conformance/ivc/Halo2Verifier.sol#L572) and [specification of rejection](certified-compiler/SPEC.md#L312).

## Gas measurements

The replay used the public test key with transcript prefix `6fef609b`. Both versions saw identical 8,420-byte calldata within each case. Each ran in a fresh Prague revm instance with solc 0.8.30, via IR, optimizer runs 1, Cancun compilation and CBOR disabled. Gas is the transaction total. Deployment costs are excluded.

| Test case | Both results | Original renderer | Checked compiler | Increase |
| --- | --- | ---: | ---: | ---: |
| Valid proof | Returned true | 1,284,473 | 1,705,174 | 420,701 |
| Invalid carried opening | Reverted with `ProofRejected()` | 1,284,375 | 1,705,076 | 420,701 |

| Non-overlapping portion of the increase | Gas | Share |
| --- | ---: | ---: |
| V3 single-point G1 precompiles | 408,000 | 96.98% |
| Remaining change from verifier entry through key copy | 6,971 | 1.66% |
| Internal execution of the external evaluator | 3,628 | 0.86% |
| All other transaction costs, net | 2,102 | 0.50% |
| **Total** | **420,701** | **100.00%** |

**Why the zero scalar still costs gas.** V3 uses the G1 multi-scalar multiplication precompile to validate the input point. Its price depends on the number of input pairs. Every call here has one pair, so the charge is 12,000 gas even with scalar zero. The trace measured gas spent, independently of the gas limit passed to the call. [EIP-2537 gas schedule](https://eips.ethereum.org/EIPS/eip-2537#gas-schedule)

**How attribution works.** The inspector checked each input against the corresponding public test calldata and verified each call succeeded. It measured cumulative execution through the verifier’s key copy, including the 34 calls. That phase rose from 9,722 to 424,693 gas, an increase of 414,971. Both paths had reached 30,976 bytes of memory by then. Subtracting the precompiles leaves 6,971 gas for the rest of the phase, including call overhead, copying and loop control. This is a phase measurement, so attributing every one of those 6,971 gas units to V3 would overstate the precision. The evaluator itself rose from 311,959 to 315,587 gas. The remaining 18 direct calls matched in address, input size and charge in both runs. The 2,102 residual is unallocated.

## Evidence and limits

- The [original export](../../proofs/solidity-verifier/tests/ivc_keccak_solidity.rs#L2383) uses a different key with transcript prefix `39e6dda9` and does not produce proof calldata. The original Lean port’s byte match applies to that export. The gas measurements apply to the two public test transactions only.
- [Decider.check_files](../Midfall/Compiler/Decider/Certificate.lean#L110) concerns checked source under its stated assumptions. [Decider.agreement](../Midfall/Compiler/Decider/Execution.lean#L97) requires two successful checked builds. It does not imply equal gas or error payloads. The [resource assumption](certified-compiler/SPEC.md#L439) leaves actual gas budgets outside the theorem. No solc-to-bytecode proof was established here.
- The companion evidence archive includes the gas inspector, unchanged public test binaries and calldata, per-call CSV, measured totals, replay hashes and a standalone reproduction command. The source contracts stayed unchanged throughout measurement.
