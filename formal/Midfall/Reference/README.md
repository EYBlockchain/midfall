# `Midfall/Reference/`: the Rust verifier as Lean functions

This directory is the Reference layer (docs/SPEC.md §3): the Rust halo2/KZG verifier of
`proofs/src/` ported to Lean, together with the contract's calldata encoding and the accumulator
check that the headline theorem's right-hand side, `Midfall.Reference.Accepts`, is built from.
The named assumptions and the precompile model it relies on are in `Midfall/Spec/`. Every file
has a module docstring with the headings of SPEC §13.4; the Rust lines each definition ports
are cited there.

## Directory map

Top level: the verdict.

| File | What it is |
|---|---|
| `Accepts.lean` | `Accepts`: the Rust verifier's full verdict on a call (proof verdict, public-input count, calldata encoding, accumulator check). |
| `Verdict.lean` | `AcceptsProof`: native verification accepts and the calldata is the contract encoding (`repack`) of the messages read; `verify_iff_msgs`. Rust: `proofs/solidity-verifier/src/test.rs:362-373`. |
| `AccumulatorVerdict.lean` | `accumulatorOk`: the accumulator in the public inputs passes Rust's `DualMSM` check. A definition, not a port: Rust `circuits/src/verifier/accumulator.rs`, `proofs/src/poly/kzg/msm.rs:284-308`. |

`Calldata/`: the contract's calldata.

| File | What it is |
|---|---|
| `Calldata/Layout.lean` | The generator's proof-calldata layout types and the repacker's errors. Rust: `proofs/solidity-verifier/src/lowering/layout/mod.rs`, `lowering/abi/proof.rs`, `api.rs`. |
| `Calldata/Codec.lean` | `encodeContractProof`, `calldataOf`, `decodeCalldata`: the calldata the contract reads, built from the messages. Not a port of Rust's conversion; agreement with it holds under the conditions in docs/port-audit.md (G1, G2). Rust: `proofs/solidity-verifier/src/lowering/calldata.rs`. |

`Common/`: shared vocabulary.

| File | What it is |
|---|---|
| `Common/Word.lean` | `Word`: the 256-bit word. |
| `Common/Bytes.lean` | Bytes, words and their big- and little-endian encodings. |
| `Common/Keccak.lean` | Keccak-256 as the EVM computes it. |
| `Common/Curve.lean` | `AdmissiblePairing`: the abstract groups and pairing every statement is stated over. |
| `Common/Codec.lean` | Scalar repr and G1 point codec of the transcript (`G1Codec`). Rust: `proofs/src/transcript/implementors.rs`. |
| `Common/Json.lean` | Typed, total JSON access for the conformance runner. |

`Exec/`: the verifier.

| File | What it ports |
|---|---|
| `Exec/Error.lean` | Errors and panics of the verifier. Rust: `proofs/src/plonk/error.rs`. |
| `Exec/Features.lean` | The cargo features the verifier branches on. Rust: `proofs/Cargo.toml`. |
| `Exec/Arith.lean` | Field arithmetic helpers (`powVartime`, `batchInvert`, `evalPolynomial`). Rust: `proofs/src/utils/arithmetic.rs`. |
| `Exec/Types.lean` | `Msg`: the messages a verifier reads (Lean-only type). |
| `Exec/Query.lean` | The query vocabulary of the commitment scheme. Rust: `proofs/src/poly/query.rs`. |
| `Exec/Circuit.lean` | The verifier-visible part of the constraint system. Rust: `proofs/src/plonk/circuit.rs`. |
| `Exec/Domain.lean` | The evaluation domain. Rust: `proofs/src/poly/domain.rs`. |
| `Exec/Transcript.lean` | The Keccak transcript. Rust: `proofs/src/transcript/`. |
| `Exec/VerifyingKey.lean` | The verifying key and its shape conditions. Rust: `proofs/src/plonk/mod.rs`. |
| `Exec/Permutation.lean` | Verifier side of the permutation argument. Rust: `proofs/src/plonk/permutation/verifier.rs`. |
| `Exec/Logup.lean` | Verifier side of the LogUp lookup argument. Rust: `proofs/src/plonk/logup/verifier.rs`. |
| `Exec/Trash.lean` | Verifier side of the trash-can argument. Rust: `proofs/src/plonk/trash/verifier.rs`. |
| `Exec/Linearization.lean` | The commitment query of the linearization polynomial. Rust: `proofs/src/plonk/linearization/verifier.rs`. |
| `Exec/Kzg/Params.lean` | KZG verifier parameters. Rust: `proofs/src/poly/kzg/params.rs`. |
| `Exec/Kzg/Msm.lean` | MSMs, `DualMSM` and the final pairing check. Rust: `proofs/src/poly/kzg/msm.rs`. |
| `Exec/Kzg/GSMul.lean` | Algebraic laws of the scalar action `gsmul` (theorems only). |
| `Exec/Kzg/Utils.lean` | Grouping of the multi-open queries. Rust: `proofs/src/poly/kzg/utils.rs`. |
| `Exec/Kzg/MultiOpen.lean` | The KZG multi-open verifier (`multi_prepare`). Rust: `proofs/src/poly/kzg/mod.rs`. |
| `Exec/Pcs.lean` | The commitment-scheme interface at KZG. Rust: `proofs/src/poly/commitment.rs`, `poly/kzg/mod.rs`. |
| `Exec/Verifier.lean` | `parse_trace`, `verify_algebraic_constraints`, `prepare`. Rust: `proofs/src/plonk/verifier.rs`. |
| `Exec/Native.lean` | The verifier's entry point, byte level and message level. Rust: `proofs/src/plonk/verifier.rs`, `proofs/solidity-verifier/src/test.rs`. |
| `Exec/Accumulator.lean` | The off-circuit KZG accumulator and its public-input codec. Rust: `circuits/src/verifier/accumulator.rs`, `msm.rs`; `proofs/solidity-verifier/src/api.rs`. |
| `Exec/TranscriptLog.lean` | What the verifier's read log records (Lean-only, for the proofs). |
| `Exec/TranscriptLogSized.lean` | Every logged record has its logged width. |
| `Exec/NativeIffMsgs.lean` | The byte-level verifier agrees with the message level (theorems only). |

`Theory/`:

| File | What it is |
|---|---|
| `Theory/Lemmas.lean` | Exponent identities relating the contract's pairing check to Rust's, kept for the algebra stage. |

## Reading order for the headline theorem's right-hand side

The right-hand side of the headline theorem is `Accepts` (docs/SPEC.md §2.3). Following its
imports:

1. `Accepts.lean`, which combines
2. `Verdict.lean` (the proof verdict and the calldata) and
3. `AccumulatorVerdict.lean` (the accumulator check).
4. `Exec/Native.lean`: the verifier's entry point, used by both.
5. `Exec/Verifier.lean`: `prepare`, and below it `Exec/Logup.lean`, `Exec/Permutation.lean`,
   `Exec/Trash.lean`, `Exec/Linearization.lean`, `Exec/Pcs.lean` with `Exec/Kzg/MultiOpen.lean`
   and `Exec/Kzg/Msm.lean`, then `Exec/VerifyingKey.lean`, `Exec/Domain.lean`,
   `Exec/Transcript.lean` and `Exec/Arith.lean`.
6. `Exec/Accumulator.lean`: the accumulator codec and check.
7. `Calldata/Codec.lean` and `Calldata/Layout.lean`: the calldata encoding.
8. `Exec/NativeIffMsgs.lean`, `Exec/TranscriptLog.lean`, `Exec/TranscriptLogSized.lean`: the
   link between the byte-level and the message-level runs.
9. `Common/`: the vocabulary all of the above use; and the named assumptions
   `Spec/Assumptions/Codec.lean` and `Spec/Assumptions/Pairing.lean`, which `Calldata/Codec.lean`
   and `Exec/Accumulator.lean` import.

## On the path and off it

Everything above is on the path to `Accepts` except:
* `Common/Json.lean`: imported only by the conformance runner (`test/conformance`).
* `Theory/Lemmas.lean`: kept for the algebra stage; nothing imports it except the root
  `Midfall.lean`.

## Testing against Rust

The conformance runner (`test/conformance/ConformanceMain.lean`, with
`test/conformance/Conformance/{Bundle,Replay,Bls12_381}.lean`) replays bundles produced by the
Rust verifier against the Reference verifier:

    lake exe midfall-conformance corpus/conformance/<bundle>

Bundles are in `formal/corpus/conformance/` (`poseidon`, `poseidon-testsrs`, `ivc`; see its
`README.md`).

## Audit

The line-by-line audit of the port against Rust, with its findings (F1 to F12, G1 to G5), is in
`formal/docs/port-audit.md`. What was copied from the earlier project, and from which commit, is
in `formal/docs/reference-port-inventory.md`.
