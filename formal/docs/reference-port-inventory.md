# Reference port: inventory

> **After this inventory was written (2026-12-21):** `Midfall/Reference/Theory/Piop.lean` (the
> one `sorry`, a placeholder nothing used) and `Midfall/Reference/Common/Except.lean` (unused)
> were removed, and `Midfall/Reference/Verdict.lean` was added. Counts below are from before.
> `Exec/NativeIffMsgs.lean` is no longer a verbatim extract: its theorem is now a corollary of a
> version for every hash (`verifyShape_iff_msgs_hash`), with the statement unchanged.
> Later the same day `Theory/Relation.lean`, `Theory/Degrees.lean` and `Exec/Poly.lean` were
> removed too (PLAN.md §3, decision 45): no statement depends on them.


Written on 2026-12-21, when the Lean port of the Rust verifier was copied from the
earlier project (`/Users/juliencoolen/midfall/formal`, branch `formal/baseline`, commit
`7730c420`, working tree clean for every copied file) into this Lake project. This is a
record of what was copied, what was cut, and what the copy contains. It is the input to
the audit of PLAN §6 Phase 2; nothing here has been audited yet.

All paths are relative to `formal/` unless they start with `proofs/`, `circuits/`,
`aggregation/` or `curves/`, which are relative to the repository root.

## 1. Setup

- Toolchain: Lean v4.35.0 (`lean-toolchain`), binaries in `.toolchain/`.
- Dependencies: `.lake/packages/` is an APFS copy-on-write clone (`cp -cR`) of the
  earlier project's built packages. `lake-manifest.json` is byte-identical to the earlier
  project's, and every package directory is checked out at its manifest revision with a
  clean work tree, so Lake fetches nothing.
- `lakefile.toml` requires the same three packages at the same revisions (ArkLib
  `d023c5d3`, mathlib `56a00585`, `vendor/yul-semantics` by path). Root `[leanOptions]`
  are `pp.unicode.fun = true`, `autoImplicit = false`; they apply to this package only.
- Clean build of this package (`rm -rf .lake/build && lake build`): 42 s wall clock,
  3,811 jobs. 64 jobs built, all of this package (50 Lean modules, 13 C objects, the
  runner executable); 4 jobs "Replayed" (VCVio's native stub archives, already built);
  every other job was an up-to-date check of a dependency. No module of mathlib, ArkLib,
  VCVio, CompPoly, batteries or YulSemantics was compiled. A no-op `lake build` takes
  under 2 s.
- Nothing imports `YulSemantics`; the vendored copy is required by the lakefile but not
  built.

## 2. What was copied where

| Earlier project | Here | Notes |
|---|---|---|
| `Midfall/Halo2/Exec/*.lean`, `Exec/Kzg/*.lean` (25 files) | `Midfall/Reference/Exec/`, `Midfall/Reference/Exec/Kzg/` | the executable port |
| `Midfall/Halo2/Spec/*.lean` (4 files) | `Midfall/Reference/Theory/` | renamed `Spec` to `Theory` so it does not clash with `Midfall/Spec/` |
| `Midfall/Common/*.lean` (7 files) | `Midfall/Reference/Common/` | |
| `Midfall/Lowering/Calldata.lean` | `Midfall/Reference/Calldata/Codec.lean` | with the cuts of §3 |
| `Midfall/Generator/*` (declarations only) | `Midfall/Reference/Calldata/Layout.lean` | verbatim extract, §3 |
| `Midfall/Lowering/Obligations.lean` (one theorem) | `Midfall/Reference/Exec/NativeIffMsgs.lean` | verbatim extract, §3 |
| `Midfall/Assumptions/*.lean` except `CurvePairing.lean` (5 files) | `Midfall/Spec/Assumptions/` | |
| `Midfall/Yul/Externals.lean` | `Midfall/Spec/Externals.lean` | needed by `Eip2537.Holds`; imports only `Common/Bytes` |
| `Conformance.lean` | `test/conformance/ConformanceMain.lean` | default bundle path changed, §6 |
| `Midfall/Conformance/{Bundle,Replay}.lean` | `test/conformance/Conformance/` | |
| `Midfall/Instances/Bls12_381.lean` | `test/conformance/Conformance/Bls12_381.lean` | concrete G1 codec used only by the replay |
| `fixtures/conformance/` | `corpus/conformance/` | `manifest.sha256` checks pass for `poseidon-testsrs` and `ivc` (`poseidon` has no manifest) |

Only `import` lines were edited, to the new module paths. Namespaces are unchanged: the
port still lives in `Midfall.Halo2` (`Midfall.Halo2.Spec` for `Theory/Piop`), the
calldata codec in `Midfall.Lowering`, the layout types in `Midfall.Generator`, the
assumptions in `Midfall.Assumptions`, the precompile model in `Midfall.Yul`, the runner
in `Midfall.Conformance` and the concrete codec in `Midfall.Instances`. Module paths and
namespaces therefore no longer match; renaming the namespaces is left to the audit.
Header comments inside the files still name the old module paths
(`-- Midfall.Halo2.Exec.Native` and so on).

Left out on purpose:

- `Midfall/Assumptions/CurvePairing.lean`: declares five `axiom`s (an assumed pairing on
  the concrete curve) and imports `Midfall/Instances/{G1Agreement,G2Codec}`, which pull in
  about 5,000 lines of concrete-curve work. Nothing in the port imports it. ADR 0004
  defers the concrete curve.
- Everything else of the earlier project: `Compiler/`, `Generator/`, `Lowering/` (except
  the two extracts), `LoweringV2/`, `LoweringV3/`, `Yul/` (except `Externals`),
  `Instances/` (except `Bls12_381`), `Security/`, `Probe/`, `Tools/`, `scripts/`,
  `docs/`.

## 3. Cuts and additions

**`Midfall/Reference/Calldata/Codec.lean`.** The original imports seven modules of the
old generator (`Generator.{Abi,Api,Calldata,Evm,Encoding,Kzg,Quotient.VmTypes}`), whose
closure is about 17,000 lines plus `Yul/Externals`. They are replaced by one import of
`Calldata/Layout.lean`, which holds the 38 declarations the codec uses (layout types and
constants, `RepackError`, `GeneratorError`, `encodeCalldata`, `fnSigVerifyProof`, byte
helpers), each copied verbatim under a `-- verbatim from <file>:<lines>` marker. Nine
theorems that state facts about the old generator could then not be compiled and were
removed; each removal is marked in the file with a `-- [reference-port cut]` comment:

| Removed | Why |
|---|---|
| `takeCommitmentSection_ok`, `foldlM_take_ok`, `foldlM_lookups_ok`, `proofLen_eq_repackedLen` | about `ProtocolPlan` and `ProofCalldataLayout.fromProtocol`, the layout builder of the old generator |
| `locationBeq_comm`, `valueBeq_comm`, `ptrBeq_comm`, `ecPointBeq_comm`, `points_subgroup_checked_generator` | about the old generator's `Location`/`Value`/`Ptr`/`EcPoint` and its precompile-coverage validator |
| `psc_hypothesis_is_a_real_constraint` (in the test namespace `CdKats`) | uses `points_subgroup_checked_generator` |

Consequence: `calldata_roundtrip` keeps its hypotheses `hlen` and `hend`
(`L.proofLen = (RepackedProofLayoutPlan.fromProofLayout L).repackedLen`,
`L.proofEnd = L.proofCptr + L.proofLen`). In the earlier project `proofLen_eq_repackedLen`
showed that every generated layout satisfies them; here nothing does yet. The layout
builder is to be re-ported under `Gen/Plan/ProofLayout` and the lemma re-proved there.

**`Midfall/Reference/Exec/NativeIffMsgs.lean`** (added). `verifyNative_iff_msgs_codec`,
the theorem that links the byte-level verifier to the message-level one, sat in
`Lowering/Obligations.lean`, a file that imports the Yul semantics and the old lowering.
Its proof uses only lemmas of `Exec/TranscriptLog.lean`, so it is copied verbatim with
its docstring, proof comment and the `variable` line of its file. It builds with the
standard three axioms.

**`test/conformance/ConformanceMain.lean`.** The default bundle directory changed from
`fixtures/conformance/poseidon` to `corpus/conformance/poseidon`, marked in the file.

No `sorry`, `axiom` or `native_decide` was added.

## 4. Files

Lines, definitions (`def`/`abbrev`/`structure`/`inductive`/`class`/`instance`) and
theorems are counted outside comments. "Exists here" is whether the Rust file is at the
same path in this worktree.

| File | Lines | Defs | Theorems | Copied from (earlier project) | Rust file(s) it ports | Exists here |
|---|--:|--:|--:|---|---|---|
| `Midfall/Reference/Calldata/Codec.lean` | 3488 | 43 | 139 | `Midfall/Lowering/Calldata.lean` | proofs/solidity-verifier/src/lowering/calldata.rs, proofs/solidity-verifier/src/evm.rs (+ the contract templates; the decoder has no Rust counterpart) | yes, yes |
| `Midfall/Reference/Calldata/Layout.lean` | 466 | 35 | 0 | extract of `Midfall/Generator/{Layout,Api,Encoding,Abi,Quotient/VmTypes,Evm,Calldata}.lean` | proofs/solidity-verifier/src/lowering/abi/proof.rs, proofs/solidity-verifier/src/lowering/layout/mod.rs, proofs/solidity-verifier/src/api.rs, proofs/solidity-verifier/src/evm.rs, proofs/solidity-verifier/src/lowering/quotient_numerator/vm/mod.rs | yes (all) |
| `Midfall/Reference/Common/Bytes.lean` | 607 | 20 | 34 | `Midfall/Common/Bytes.lean` | - (byte vocabulary) | - |
| `Midfall/Reference/Common/Codec.lean` | 116 | 10 | 0 | `Midfall/Common/Codec.lean` | proofs/src/transcript/implementors.rs | yes |
| `Midfall/Reference/Common/Curve.lean` | 81 | 2 | 0 | `Midfall/Common/Curve.lean` | - (abstract pairing interface) | - |
| `Midfall/Reference/Common/Except.lean` | 72 | 1 | 3 | `Midfall/Common/Except.lean` | - (helper) | - |
| `Midfall/Reference/Common/Json.lean` | 117 | 11 | 0 | `Midfall/Common/Json.lean` | - (conformance helper) | - |
| `Midfall/Reference/Common/Keccak.lean` | 59 | 6 | 0 | `Midfall/Common/Keccak.lean` | - (wraps VCVio's Keccak) | - |
| `Midfall/Reference/Common/Word.lean` | 3 | 1 | 0 | `Midfall/Common/Word.lean` | - | - |
| `Midfall/Reference/Exec/Accumulator.lean` | 2738 | 84 | 79 | `Midfall/Halo2/Exec/Accumulator.lean` | circuits/src/verifier/accumulator.rs, circuits/src/verifier/msm.rs, aggregation/src/ivc/verifier.rs, proofs/solidity-verifier/src/api.rs | yes (all) |
| `Midfall/Reference/Exec/Arith.lean` | 493 | 26 | 0 | `Midfall/Halo2/Exec/Arith.lean` | proofs/src/utils/arithmetic.rs | yes |
| `Midfall/Reference/Exec/Circuit.lean` | 2201 | 162 | 0 | `Midfall/Halo2/Exec/Circuit.lean` | proofs/src/plonk/circuit.rs | yes |
| `Midfall/Reference/Exec/Domain.lean` | 367 | 12 | 0 | `Midfall/Halo2/Exec/Domain.lean` | proofs/src/poly/domain.rs | yes |
| `Midfall/Reference/Exec/Error.lean` | 60 | 6 | 0 | `Midfall/Halo2/Exec/Error.lean` | proofs/src/plonk/error.rs | yes |
| `Midfall/Reference/Exec/Features.lean` | 36 | 2 | 0 | `Midfall/Halo2/Exec/Features.lean` | cargo features (proofs/solidity-verifier/Cargo.toml) | yes |
| `Midfall/Reference/Exec/Kzg/GSMul.lean` | 84 | 0 | 7 | `Midfall/Halo2/Exec/Kzg/GSMul.lean` | - (lemmas) | - |
| `Midfall/Reference/Exec/Kzg/Msm.lean` | 249 | 23 | 0 | `Midfall/Halo2/Exec/Kzg/Msm.lean` | proofs/src/poly/kzg/msm.rs | yes |
| `Midfall/Reference/Exec/Kzg/MultiOpen.lean` | 512 | 25 | 0 | `Midfall/Halo2/Exec/Kzg/MultiOpen.lean` | proofs/src/poly/kzg/mod.rs | yes |
| `Midfall/Reference/Exec/Kzg/Params.lean` | 49 | 3 | 0 | `Midfall/Halo2/Exec/Kzg/Params.lean` | proofs/src/poly/kzg/params.rs | yes |
| `Midfall/Reference/Exec/Kzg/Utils.lean` | 411 | 23 | 0 | `Midfall/Halo2/Exec/Kzg/Utils.lean` | proofs/src/poly/kzg/utils.rs | yes |
| `Midfall/Reference/Exec/Linearization.lean` | 166 | 5 | 0 | `Midfall/Halo2/Exec/Linearization.lean` | proofs/src/plonk/linearization/verifier.rs | yes |
| `Midfall/Reference/Exec/Logup.lean` | 465 | 22 | 0 | `Midfall/Halo2/Exec/Logup.lean` | proofs/src/plonk/logup/verifier.rs | yes |
| `Midfall/Reference/Exec/Native.lean` | 294 | 10 | 0 | `Midfall/Halo2/Exec/Native.lean` | proofs/solidity-verifier/src/test.rs (the composition), proofs/src/plonk/verifier.rs | yes, yes |
| `Midfall/Reference/Exec/NativeIffMsgs.lean` | 123 | 0 | 1 | extract of `Midfall/Lowering/Obligations.lean:189-192, 822-914` | - (theorem) | - |
| `Midfall/Reference/Exec/Pcs.lean` | 111 | 5 | 0 | `Midfall/Halo2/Exec/Pcs.lean` | proofs/src/poly/commitment.rs | yes |
| `Midfall/Reference/Exec/Permutation.lean` | 659 | 30 | 0 | `Midfall/Halo2/Exec/Permutation.lean` | proofs/src/plonk/permutation/verifier.rs | yes |
| `Midfall/Reference/Exec/Poly.lean` | 455 | 8 | 0 | `Midfall/Halo2/Exec/Poly.lean` | proofs/src/poly/mod.rs | yes |
| `Midfall/Reference/Exec/Query.lean` | 183 | 13 | 0 | `Midfall/Halo2/Exec/Query.lean` | proofs/src/poly/query.rs | yes |
| `Midfall/Reference/Exec/Transcript.lean` | 340 | 30 | 0 | `Midfall/Halo2/Exec/Transcript.lean` | proofs/src/transcript/mod.rs, proofs/src/transcript/implementors.rs | yes, yes |
| `Midfall/Reference/Exec/TranscriptLog.lean` | 3503 | 22 | 218 | `Midfall/Halo2/Exec/TranscriptLog.lean` | - (theory) | - |
| `Midfall/Reference/Exec/TranscriptLogSized.lean` | 707 | 2 | 51 | `Midfall/Halo2/Exec/TranscriptLogSized.lean` | - (theory) | - |
| `Midfall/Reference/Exec/Trash.lean` | 285 | 15 | 0 | `Midfall/Halo2/Exec/Trash.lean` | proofs/src/plonk/trash/verifier.rs | yes |
| `Midfall/Reference/Exec/Types.lean` | 18 | 1 | 0 | `Midfall/Halo2/Exec/Types.lean` | - | - |
| `Midfall/Reference/Exec/Verifier.lean` | 1428 | 61 | 0 | `Midfall/Halo2/Exec/Verifier.lean` | proofs/src/plonk/verifier.rs | yes |
| `Midfall/Reference/Exec/VerifyingKey.lean` | 266 | 7 | 0 | `Midfall/Halo2/Exec/VerifyingKey.lean` | proofs/src/plonk/mod.rs | yes |
| `Midfall/Reference/Theory/Degrees.lean` | 1185 | 74 | 6 | `Midfall/Halo2/Spec/Degrees.lean` | - (theory) | - |
| `Midfall/Reference/Theory/Lemmas.lean` | 143 | 2 | 7 | `Midfall/Halo2/Spec/Lemmas.lean` | - (theory) | - |
| `Midfall/Reference/Theory/Piop.lean` | 69 | 1 | 0 | `Midfall/Halo2/Spec/Piop.lean` | - (placeholder, contains the one `sorry`) | - |
| `Midfall/Reference/Theory/Relation.lean` | 274 | 22 | 0 | `Midfall/Halo2/Spec/Relation.lean` | proofs/src/plonk/circuit.rs, proofs/src/poly/domain.rs | yes, yes |
| `Midfall/Spec/Assumptions/BasePrime.lean` | 282 | 2 | 13 | `Midfall/Assumptions/BasePrime.lean` | - | - |
| `Midfall/Spec/Assumptions/Codec.lean` | 541 | 7 | 17 | `Midfall/Assumptions/Codec.lean` | - | - |
| `Midfall/Spec/Assumptions/Eip2537.lean` | 1414 | 21 | 74 | `Midfall/Assumptions/Eip2537.lean` | - (EIP-2537) | - |
| `Midfall/Spec/Assumptions/Pairing.lean` | 84 | 3 | 1 | `Midfall/Assumptions/Pairing.lean` | cites `curves/src/bls12_381/scalar.rs` | NO (the scalar field is `curves/src/bls12_381/fq.rs`) |
| `Midfall/Spec/Assumptions/TwoAdicity.lean` | 770 | 18 | 48 | `Midfall/Assumptions/TwoAdicity.lean` | - | - |
| `Midfall/Spec/Externals.lean` | 1318 | 130 | 0 | `Midfall/Yul/Externals.lean` | - (EIP-2537 / EIP-198 byte model) | - |
| `test/conformance/Conformance/Bls12_381.lean` | 365 | 23 | 0 | `Midfall/Instances/Bls12_381.lean` | curves/src/bls12_381/fq.rs, curves/src/bls12_381/g1.rs | yes, yes (but see §10, item 12) |
| `test/conformance/Conformance/Bundle.lean` | 251 | 20 | 0 | `Midfall/Conformance/Bundle.lean` | - | - |
| `test/conformance/Conformance/Replay.lean` | 253 | 18 | 0 | `Midfall/Conformance/Replay.lean` | - | - |
| `test/conformance/ConformanceMain.lean` | 99 | 4 | 0 | `Conformance.lean` | - | - |

Totals: `Midfall/Reference/` 34 files, 22,883 lines; `Midfall/Spec/` 6 files, 4,409
lines; `test/conformance/` 4 files, 968 lines. 1,071 definitions and 698 theorems in all.
150 `#eval` known-answer checks run during the build; all 148 that print a Boolean print
`true`.
(Since 2026-12-21 the 122 Boolean checks that remain after the removal of three files are
`#guard` commands: the build fails if one is false. See `port-audit.md`, last entry.)

Modules imported by nothing but the root `Midfall.lean`: `Calldata.Codec`,
`Common.Except`, `Exec.Kzg.GSMul`, `Exec.NativeIffMsgs`, `Exec.Poly`, `Theory.Degrees`,
`Theory.Lemmas`, `Theory.Piop`, `Spec.Assumptions.Eip2537`, `Spec.Assumptions.TwoAdicity`.

**Rust pin.** The earlier project's `BASELINE.md` pins the port to Rust commit
`2d52f24` (plus three merged quotient-VM branches). From `2d52f24` to this worktree's
`HEAD` (`33281c5`), `proofs/src/` changed only in comments and imports
(`proofs/src/poly/kzg/utils.rs` doc comment, `proofs/src/transcript/implementors.rs`
`use` lines), so cited line numbers there are off by up to 2 lines but no verifier
behaviour changed; `circuits/src/verifier/` did not change. In `proofs/solidity-verifier/`
the generator and templates changed (`api.rs`, `lowering/layout/mod.rs`, `test.rs`,
`AccumulatorHelpers.yul`, `VkLoading.yul`, `Halo2VerifyingKey.sol`, `Constants.sol`;
commit `46d28d2` adds the quotient-certificate-hash check and a VK header word), which
affects citations in `Calldata/`, `Exec/Accumulator.lean` and `Exec/Native.lean`.

## 5. Scan for escape hatches

Searched outside comments and strings, in `Midfall/`, `test/` and `Midfall.lean`, for
`sorry`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `partial`, `implemented_by`,
`opaque`, `@[extern]`.

| Keyword | Hits |
|---|---|
| `sorry` | 1: `Midfall/Reference/Theory/Piop.lean:67`, `def accepts ... : Prop := sorry` |
| all others | 0 |

`decide` (kernel) occurs 221 times; 33 `set_option maxHeartbeats`/`maxRecDepth` lines.
A scan of all 4,366 constants of this package with `Lean.collectAxioms` finds only
`propext`, `Classical.choice`, `Quot.sound`, except `Midfall.Halo2.Spec.accepts`, which
uses `sorryAx`. Nothing depends on `accepts`.

## 6. Axioms of the main declarations

```
'Midfall.Halo2.verifyNative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Midfall.Halo2.verifyMsgs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Midfall.Halo2.prepare' depends on axioms: [propext, Classical.choice, Quot.sound]
'Midfall.Halo2.prepareMsgs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Midfall.Halo2.decodeRust' depends on axioms: [propext, Classical.choice, Quot.sound]
'Midfall.Halo2.DualMSM.check' depends on axioms: [propext, Classical.choice, Quot.sound]
'Midfall.Lowering.decodeCalldata' depends on axioms: [propext, Classical.choice, Quot.sound]
'Midfall.Lowering.calldataOf' depends on axioms: [propext]
'Midfall.Lowering.calldata_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
'Midfall.Lowering.calldata_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'Midfall.Lowering.repack_spec_of_decodeRust' depends on axioms: [propext, Classical.choice, Quot.sound]
'Midfall.Halo2.transcript_log_concat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Midfall.Halo2.decodeRust_recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Midfall.Lowering.verifyNative_iff_msgs_codec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Midfall.Halo2.KzgAcc.check' depends on axioms: [propext, Classical.choice, Quot.sound]
'Midfall.Assumptions.frFc_isWellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 7. Signatures

Copied verbatim. Docstrings shortened to their first line where marked `…`.

`Midfall/Reference/Exec/Native.lean:30-46`, namespace `Midfall.Halo2`:

```lean
variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- Runtime data required by the §9.2 verifier path. -/
structure VerifierEnv (p : ℕ) [Fact (Nat.Prime p)] (G₁ G₂ Gₜ : Type)
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ] where
  g1 : G1Codec G₁
  field : FieldConsts (Fr p)
  delta : Fr p
  fewerPointSetsRuntime : Bool
```

`Native.lean:50`: `abbrev Hash := Bytes → H256`

`Native.lean:213-217`:

```lean
def prepare (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁)
    (committed : List (List G₁)) (inst : List (List (List (Fr p)))) :
    TranscriptM (DualMSM (Fr p) G₁ G₂ Gₜ) :=
  prepareWith (Gₜ := Gₜ) E F vk committed inst
```

`Native.lean:221-232`:

```lean
def verifyNative {Gₜ : Type} [Group Gₜ] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (proof : Bytes) :
    Except Fault Unit := do
  -- Gₜ is a phantom of DualMSM, so it has to be named: nothing in the
  -- arguments pins it.
  let m := prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]
  let (g, t) ← StateT.run m (Transcript.initFromBytes proof)
  t.assertEmpty
  unless DualMSM.check g params do throw (Fault.error Error.opening)
```

`Native.lean:242-244` (body at 245-260):

```lean
def decodeRust (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes) :
    Option (List (Msg (Fr p) G₁)) := do
```

`Native.lean:269-283`:

```lean
def prepareMsgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    Except Fault (DualMSM (Fr p) G₁ G₂ Gₜ) := do
  …
  let bytes := ms.foldl (init := Bytes.empty)
    (fun acc m => ByteArray.append acc (msgWire E m))
  let (g, t) ← (prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
    (Transcript.initWithHash H bytes)
  t.assertEmpty
  pure g
```

`Native.lean:287-292`:

```lean
def verifyMsgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    Except Fault Unit := do
  let g ← prepareMsgs (Gₜ := Gₜ) E H F vk inst ms
  unless DualMSM.check g params do throw (Fault.error Error.opening)
```

`Midfall/Reference/Exec/Kzg/Msm.lean:171-173` and `:222-233`, namespace
`Midfall.Halo2.DualMSM`:

```lean
structure DualMSM (F G₁ G₂ Gₜ : Type) where
  left : MSMKZG F G₁
  right : MSMKZG F G₁

def check {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)]
    [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g : DualMSM (Fr p) G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂) : Bool :=
  let left := g.left.eval
  let right := g.right.eval
  decideBool (P.decEqGₜ
    (Additive.toMul
      (P.e (Additive.ofMul left) (Additive.ofMul params.sG2Prepared) +
       P.e (Additive.ofMul right) (Additive.ofMul params.nG2Prepared))) 1)
```

`Midfall/Reference/Exec/VerifyingKey.lean:41-56`, namespace `Midfall.Halo2`
(field docstrings omitted). There is a second `VerifyingKey`, the permutation argument's,
at `Exec/Permutation.lean:130` (`Midfall.Halo2.Permutation.VerifyingKey (G₁ : Type)`).

```lean
structure VerifyingKey (Fr G₁ : Type) where
  domain : EvaluationDomain Fr
  fixedCommitments : Array G₁
  permutation : Permutation.VerifyingKey G₁
  cs : ConstraintSystem Fr
  csDegree : Nat
  transcriptRepr : Fr
```

`Midfall/Reference/Exec/Features.lean:10-34` (field docstrings and the TODO omitted;
see §9):

```lean
structure Features where
  committedInstances : Bool
  truncatedChallenges : Bool
  outerFewerPointSets : Bool
  outerSingleHCommitment : Bool

def Features.solidity : Features where
  committedInstances := true
  truncatedChallenges := true
  outerFewerPointSets := false
  outerSingleHCommitment := false
```

`Midfall/Reference/Exec/Types.lean:14-16`:

```lean
inductive Msg (Fr G₁ : Type) where
  | g1 (P : G₁)
  | fr (s : Fr)
```

`Midfall/Reference/Exec/Error.lean:41-58`:

```lean
inductive Error where
  | synthesis (msg : String)
  | invalidInstances
  | constraintSystemFailure
  | boundsFailure
  | opening
  | transcript (k : IoErrorKind)
  | notEnoughRowsAvailable (current_k : Nat)
  | instanceTooLarge
  | notEnoughColumnsForConstants
  | columnNotInPermutation (col : ColumnAny)
  | tableError (e : TableError)
  | srsError (srs_k circuit_k : Nat)

/-- A verifier failure: a typed error, or a panic site (port rule R4). -/
inductive Fault where
  | error (e : Error)
  | panic (site : String)
```

`Midfall/Reference/Exec/Transcript.lean:86-104` (field docstrings omitted) and `:106`:

```lean
structure Transcript where
  state : Bytes
  buffer : Bytes
  pos : Nat
  hash : Bytes → H256 := keccak256
  log : Array (Nat × Bytes) := #[]

abbrev TranscriptM := StateT Transcript (Except Fault)
```

`Midfall/Reference/Calldata/Codec.lean:270-272` and `:328-345`, namespace
`Midfall.Lowering` (`ProofCalldataLayout` is in `Calldata/Layout.lean`, namespace
`Midfall.Generator`):

```lean
def calldataOf {G₁ : Type} (c : G1Codec G₁) (ms : List (Msg (Fr p) G₁))
    (inst : List Word256) : Bytes :=
  encodeCalldataRaw (encodeContractProof c ms) inst

def decodeCalldata {G₁ : Type} (L : ProofCalldataLayout) (numInstances : Nat)
    (c : G1Codec G₁) (cd : Bytes) :
    Option (List (Msg (Fr p) G₁) × Array Word256) := do
  let plan := RepackedProofLayoutPlan.fromProofLayout L
  let numInstCptr := L.proofEnd
  let instCptr := numInstCptr + 32
  guard (bytesTake cd 0 4 == some Midfall.Generator.fnSigVerifyProof)  -- solc dispatcher
  guard (L.proofCptr == Midfall.Generator.abiVerifyProofProofCptr)     -- 0x64
  guard (L.proofEnd == L.proofCptr + L.proofLen)                       -- attack fix
  guard ((cdWord cd 4).toNat == 0x40 &&
         (cdWord cd 0x24).toNat == numInstCptr - 4)                    -- Halo2Verifier.sol:148
  guard ((cdWord cd 0x44).toNat == L.proofLen)                         -- VkLoading.yul:101
  guard ((cdWord cd numInstCptr).toNat == numInstances)                -- VkLoading.yul:102
  guard (cd.size == instCptr + 32 * numInstances)                      -- VkLoading.yul:106-112
  let (ms, cur) ← decodeSlots (p := p) c cd plan.slots L.proofCptr
  guard (cur == numInstCptr)                                           -- TranscriptProofParser.yul:416
  let inst := (List.range numInstances).map (fun i => cdWord cd (instCptr + 32 * i))
  guard (inst.all (fun w => w.toNat < p))                              -- TranscriptProofParser.yul:63-68
  pure (ms, inst.toArray)
```

`Midfall/Spec/Assumptions/Eip2537.lean:130-165`, namespace `Midfall.Assumptions`
(clause docstrings omitted; `PairingProduct := Bytes -> Bool` is
`Spec/Externals.lean:941`; `G2Enc` is `Eip2537.lean:105`):

```lean
structure Eip2537.Holds (c : G1Codec G₁) (c₂ : G2Enc G₂) (product : PairingProduct) : Prop where
  g1Valid : ∀ Q : G₁, ∃ pt, g1Of? (c.toEip Q) = some pt ∧ g1PointMsmValid pt = true
  g2Valid : ∀ R : G₂, ∃ pt, g2Of? (c₂.toEip R) = some pt ∧ g2PointValid pt = true
  pairing2 : ∀ (P₁ P₂ : G₁) (Q₁ Q₂ : G₂),
    product (pairingFrame [(c.toEip P₁, c₂.toEip Q₁), (c.toEip P₂, c₂.toEip Q₂)]) = true ↔
      P.e (Additive.ofMul P₁) (Additive.ofMul Q₁) +
        P.e (Additive.ofMul P₂) (Additive.ofMul Q₂) = 0
  g1Add : ∀ P₁ P₂ : G₁,
    g1AddOutput (g1AddFrame (c.toEip P₁) (c.toEip P₂)) = some (c.toEip (P₁ * P₂))
  g1Msm1 : ∀ (Q : G₁) (s : Fr p),
    g1MsmOutput (g1MsmFrame [(c.toEip Q, frToInputBE s)]) = some (c.toEip (gsmul s Q))
  g1Decodes : ∀ b : Bytes, b.size == g1Bytes →
    (∃ pt, g1Of? b = some pt ∧ g1PointMsmValid pt = true) →
      ∃ Q, c.ofEip? b = some Q ∧ c.toEip Q = b
```

`Midfall/Reference/Common/Codec.lean:81-85`, namespace `Midfall`:

```lean
structure G1Codec (G₁ : Type) where
  ofCompressed? : Bytes → Option G₁
  toCompressed : G₁ → Bytes
  toEip : G₁ → Bytes
  ofEip? : Bytes → Option G₁
```

`Midfall/Spec/Assumptions/Codec.lean:75-92`, namespace `Midfall.Assumptions` (clause
docstrings omitted):

```lean
structure G1CodecLaws {G₁ : Type} [Group G₁] (c : G1Codec G₁) : Prop where
  eipRoundtrip : c.eipRoundtrip
  compressedRoundtrip : c.compressedRoundtrip
  ofEip_toEip : ∀ Q : G₁, c.ofEip? (c.toEip Q) = some Q
  eipShape : ∀ Q : G₁, Q ≠ 1 → ∃ x y : Nat, x < pBase ∧ y < pBase ∧ ¬ (x = 0 ∧ y = 0) ∧
    c.toEip Q = natToBytesBE 0 16 ++ natToBytesBE x 48 ++ natToBytesBE 0 16 ++ natToBytesBE y 48
  toEip_one : c.toEip 1 = natToBytesBE 0 128
  compressedWidth : ∀ Q : G₁, (c.toCompressed Q).size = g1CompressedWidth
  eipWidth : ∀ Q : G₁, (c.toEip Q).size = g1EipWidth
```

`Midfall/Reference/Exec/NativeIffMsgs.lean`, namespace `Midfall.Lowering`:

```lean
theorem verifyNative_iff_msgs_codec (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes) (hc : E.g1.compressedRoundtrip) :
    verifyNative (Gₜ := Gₜ) E F params vk inst π = .ok () ↔
    ∃ ms, decodeRust (Gₜ := Gₜ) E F vk inst π = some ms ∧
      verifyMsgs (Gₜ := Gₜ) E keccak256 F params vk inst ms = .ok ()
```

## 8. Three facts

**(a) Truncated challenges are implemented and switched by `Features`. Confirmed.**
`Features.truncatedChallenges` (`Exec/Features.lean:15`) is `true` in `Features.solidity`
(`:32`). `truncate` (`Exec/Arith.lean:283-286`, rust `arithmetic.rs:247-252`) and
`truncatedPowers` (`Exec/Arith.lean:305-307`) are selected on the flag at
`Exec/Kzg/MultiOpen.lean:135` (x1 powers), `:183`, `:185`, `:195` (x4 powers) and `:285`
(x3), and in `Exec/Accumulator.lean:888` (`KzgAcc.accumulate`). Caveat: the value of the
flag for a deployment is the open `TODO(BASELINE)` at `Exec/Features.lean:29`; the
`solidity-verifier` crate's default feature set is empty
(`proofs/solidity-verifier/Cargo.toml:50-51`, `truncated-challenges` at `:73`).

**(b) The native verify entry point rejects trailing proof bytes. Confirmed.**
`verifyNative` calls `t.assertEmpty` after `prepare` (`Exec/Native.lean:231`);
`Transcript.assertEmpty` (`Exec/Transcript.lean:159-161`) fails with
`Error.transcript IoErrorKind.notFound` unless `t.buffer.size == t.pos`; the KAT
`transcriptKat_trailing` (`:239-242`) checks a 5-byte buffer is rejected. `prepareMsgs`
does the same (`Native.lean:282`), and `decodeRust` returns `none` on leftover bytes
(`Native.lean:253`).

**(c) `Accumulator.lean` models the contract's batched accumulator check and is not
called by the native verify path. Confirmed, with a correction.** The header
(`Exec/Accumulator.lean:26-44`) says the file models the contract's accumulator, and
the batching scalar `alphaOf` (`:1068`) and `batchedCheck` (`:1090`) are the contract's.
Nothing on the native path uses it: `Exec/Native.lean:14-26` does not import it, and
neither `verifyNative` nor `verifyMsgs` mentions an accumulator. The correction: parts of
`circuits/src/verifier/accumulator.rs` ARE ported. `KzgAcc.check` (`:817-826`) is
`Accumulator::check` (`accumulator.rs:135-149`), and `trivial`, `collapse`,
`fullyCollapse`, `fromDualMsm`, `asPublicInput` are ported too. What is missing for the
Rust verdict is (i) the batching scalar of `verify_final`
(`aggregation/src/ivc/verifier.rs:111-151`): `KzgAcc.accumulate` (`:878`) takes `r` as an
argument because the Poseidon sponge that derives it is not ported (`:859-870`, `:1132`),
and (ii) a composition of the native verifier with the accumulator check. So
`accumulatorOk` of SPEC §2.3 can be built on `KzgAcc.check`, but the decode of the
accumulator from the instances that it needs on the Rust side, and its fixed bases,
still have to be stated.

## 9. Comments that admit a difference, a simplification or an open point

`grep -niE 'TODO|FIXME|XXX|differs|simplif|not model|unverified|assume'` over
`Midfall/` and `test/`, 39 lines. Most are statements that something is *not* assumed;
the ones that matter are listed after the table.

| Where | Line |
|---|---|
| `Midfall/Reference/Calldata/Codec.lean:3088` | the contract encoding. No width schedule beyond `hsched` is assumed here: deriving |
| `Midfall/Reference/Calldata/Layout.lean:67` | assume the widths agree. toU256BeBytes_ok pins the domain the reference can |
| `Midfall/Reference/Calldata/Layout.lean:114` | HAZARD 5, stated at the site rather than assumed away: `item_count * |
| `Midfall/Reference/Calldata/Layout.lean:124` | the Nat reading differs from neither. proofSection_arithNoWrap_ok asserts the |
| `Midfall/Reference/Common/Curve.lean:14` | -- at all: per D-P36a an AdmissiblePairing on the exhibited groups is ASSUMED, as five named |
| `Midfall/Reference/Common/Curve.lean:35` | assume: three prime-order groups over `ZMod p`, a bilinear (by type) map, |
| `Midfall/Reference/Exec/Accumulator.lean:814` | accumulator.rs:153-173 is not ported: it differs only by two |
| `Midfall/Reference/Exec/Circuit.lean:595` | performs no check and no simplification. -/ |
| `Midfall/Reference/Exec/Circuit.lean:618` | simplification, so `0 - x` is `Negated(x)` while `x + 0` is `x`. -/ |
| `Midfall/Reference/Exec/Circuit.lean:658` | view of a `ConstraintSystem` assumes has already happened. Recorded because |
| `Midfall/Reference/Exec/Circuit.lean:1171` | unverified copy of the same formatting in the tree. Recorded because the pin |
| `Midfall/Reference/Exec/Circuit.lean:1310` | caller (plonk/permutation.rs:246-272 through `get_any_query_index`) assumes |
| `Midfall/Reference/Exec/Circuit.lean:1531` | what `phases()` below assumes when it renders `0..=max_phase`. |
| `Midfall/Reference/Exec/Circuit.lean:1925` | degree, so `0 * (a*b)` has degree 0 where the unsimplified product has 2, and |
| `Midfall/Reference/Exec/Circuit.lean:1926` | `ConstraintSystem::degree` reads the simplified tree. -/ |
| `Midfall/Reference/Exec/Features.lean:29` | TODO(BASELINE): confirm against the frozen baseline's deploy command line. -/ |
| `Midfall/Reference/Exec/Logup.lean:220` | does not assume. -/ |
| `Midfall/Reference/Exec/Native.lean:140` | common/challenge prefixes, implementors.rs) is not modelled - plan Section 1 |
| `Midfall/Reference/Exec/Poly.lean:77` | `// TODO: these errors need to be cleaned up`. |
| `Midfall/Reference/Exec/Poly.lean:313` | not "simplify" that negation. |
| `Midfall/Reference/Exec/Poly.lean:430` | are distinct inhabitants (`rotationTag` differs) but the same rotation |
| `Midfall/Reference/Exec/VerifyingKey.lean:108` | enabled; the instance-absorb path at verifier.rs:92-101 assumes it. |
| `Midfall/Reference/Exec/VerifyingKey.lean:233` | -- assumed. The permutation argument has no columns, so the commitment count is |
| `Midfall/Reference/Theory/Degrees.lean:668` | /-- `srsBound idx` - the SRS size the statements assume. |
| `Midfall/Reference/Theory/Degrees.lean:899` | that change is not obvious, so the flag is required OFF rather than assumed |
| `Midfall/Reference/Theory/Relation.lean:93` | and S1/S6 assume `numChallenges = 0`, so no challenge occurs. |
| `Midfall/Reference/Theory/Relation.lean:173` | rather than assumed: `usable` is whatever `blindingFactors` allows. -/ |
| `Midfall/Spec/Assumptions/BasePrime.lean:30` | -- statement. Nothing is assumed. |
| `Midfall/Spec/Assumptions/Eip2537.lean:1185` | 'AdmissiblePairing' already assumes. So the clause is discharged by DEFINING the product from |
| `Midfall/Spec/Assumptions/Eip2537.lean:1186` | 'P.e', exactly as decision D-P1 intended: the design assumes the pairing, it never asked |
| `Midfall/Spec/Assumptions/Eip2537.lean:1194` | 'FrameLaws' together with the two frame widths. Nothing else is assumed - no curve, no field, |
| `Midfall/Spec/Assumptions/Eip2537.lean:1271` | /-- **THE PAIRING PRODUCT, DEFINED FROM THE ASSUMED PAIRING.** On a frame the codecs emit, |
| `Midfall/Spec/Assumptions/Pairing.lean:57` | precompile behaviour on revm in Phase 5, not assumed: a wrong p would make |
| `Midfall/Spec/Assumptions/TwoAdicity.lean:218` | either - this constrains what the PROOFS may assume, not what the verifier computes). |
| `Midfall/Spec/Externals.lean:49` | -- \| the G1ADD and G1MSM results \| computed, not assumed \| |
| `Midfall/Spec/Externals.lean:206` | /-- bs[i, i+n) right-padded with zero bytes: EIP-198's "Call data is assumed to |
| `Midfall/Spec/Externals.lean:1071` | pairs, so the alignment of g1MsmDiscount is checked and not assumed. |
| `test/conformance/Conformance/Replay.lean:211` | let r3 := r2.eq ("squeeze/" ++ name ++ "/absorbed_before") before st.since "the absorb stream since the previous squeeze differs" |
| `test/conformance/ConformanceMain.lean:78` | IO.println ("  note: the exported proof differs from the committed " |

The ones that matter: `Exec/Features.lean:29` (the production feature set is
unconfirmed), `Exec/Native.lean:140` (the Blake2b transcript is not modelled; only
Keccak), `Exec/Accumulator.lean:814` (the trace twin of `check` is not ported),
`Exec/Poly.lean:77` (quotes a Rust TODO).

The same files use other words for the same thing. `divergen|deviat|not ported|out of
scope|unproven|not proved|NOT model|clamps` finds 80 more lines in `Midfall/Reference`
and `Midfall/Spec`; nearly all record prover or keygen code left out by design, or a
forced rename. The ones about verifier behaviour: `Exec/Arith.lean:279-282` (`truncate`
clamps where Rust would panic, equal for fields up to 256 bits), `Exec/Accumulator.lean:1053`
(three divergences of `decodeAcc` from the Rust), `Exec/Domain.lean:92` (panic sites and
divergences), `Spec/Externals.lean:55` (divergences of the precompile model), and
`Common/Codec.lean:69-75` (`ofEip?` is meant to be subgroup-checked; the concrete codec
checks on-curve only, "a live obligation").

## 10. Documentation debt

- `linter.missingDocs`, run once per file with `lake env lean -Dlinter.missingDocs=true`
  (the lakefile was not changed): 436 warnings. By folder: `Reference/Exec` 217,
  `Reference/Exec/Kzg` 33, `Reference/Theory` 51, `Reference/Common` 15,
  `Reference/Calldata` 13, `Spec` 20, `Spec/Assumptions` 6, `test/conformance` 81.
  Worst files: `Exec/Circuit.lean` 70, `Exec/Verifier.lean` 57,
  `test/conformance/Conformance/Bundle.lean` 42, `Theory/Degrees.lean` 33. The linter does
  not look at theorems, so this undercounts SPEC §13.4.
- Module docstrings: of the 49 files under `Midfall/` and `test/`, 3 have a `/-! … -/`
  module docstring before their first declaration (`Theory/Lemmas.lean` and the two new
  extracts). The other 46 open with a `-- |` line-comment header, which documentation
  tools do not see (`Common/Except.lean` uses `/- … -/`, `Common/Word.lean` has none).
  None has the six headings SPEC §13.4 asks for.

## 11. Looks wrong, suspicious, or weaker than its comments say

Listed, not fixed.

1. `Theory/Piop.lean:64-67`: `accepts` is `sorry`. It is a placeholder for a
   soundness-direction spec (`verifyMsgs_iff_spec`), which ADR 0004 puts out of scope.
   Nothing imports the file.
2. `Exec/Native.lean:4-7`: the header says the bodies are "filled in during Phase 2 and
   tracked in formal/SORRY.md until then". They are filled in. The "Historical blocker
   analysis" block (`:52-160`) says at `:112-118` that `verifyNative_iff_msgs` is not
   proved; `verifyNative_iff_msgs_codec` is proved (now in `Exec/NativeIffMsgs.lean`).
   The re-pin sketch at `:148-156` names a field `fc`; the structure's field is `field`.
3. `Exec/Native.lean:191-202` and `:221-232`: `verifyNativeWith` and `verifyNative` have
   identical bodies, and `prepare` is an alias of `prepareWith` (`:213-217`). Two names
   for each.
4. `Exec/Native.lean:229`, `:252`, `:280`: every entry point fixes one proof, one
   committed instance column holding the identity (`[[1]]`), and one public column
   (`[[inst.toList]]`). The Reference verdict is therefore defined only for that shape.
   That matches the generated contract, but it is a restriction of the Rust verifier and
   belongs in the supported class.
5. `Exec/Native.lean:46` with `TranscriptLog.lean:643`: the fewer-point-sets behaviour
   is `F.outerFewerPointSets && E.fewerPointSetsRuntime`. The second switch lives in the
   environment, so a Reference verdict depends on `E` beyond codec and constants, and the
   statements must pin it.
6. `Exec/Features.lean:29`: `TODO(BASELINE)`. `Features.solidity` is an unconfirmed
   guess at the deployed feature set; see §8 (a).
7. `Calldata/Codec.lean` (`decodeSlots`, comment above it): the decoder decodes each G1
   block with `c.ofEip?` at parse time, while the contract accepts the bytes there and
   only rejects bad points later, inside precompile calls. The two agree only through
   `Eip2537.Holds.g1Decodes`. The comment says so; the gap is real.
8. `Common/Codec.lean:69-75`: `ofEip?` is specified as subgroup-checked, but no instance
   does that; "a live obligation against plan 9.1".
9. `calldata_roundtrip` (`Calldata/Codec.lean:1834`) needs `hlen`/`hend`; the lemma that
   discharged them for generated layouts was cut (§3). Its docstring still says "together
   they are what proofLen_eq_repackedLen delivers".
10. `decodeCalldata` returns instance words (`Array Word256`) while `verifyMsgs` takes
    `Array (Fr p)`. The conversion `instOfWords?` lived in the old lowering and was not
    copied. SPEC §2.3 uses `decodeCalldata (proofLayout vk cfg) …`; `proofLayout` does
    not exist here (the layout builder was cut).
11. `Eip2537.Holds` covers G1ADD, a one-pair G1MSM, and a two-pair pairing. The contract
    templates also contain a multi-pair G1MSM
    (`proofs/solidity-verifier/templates/partials/verifier/QuotientAndLinearization.yul:121`,
    on a trace path). Whether every call the generated contract makes has one of the
    three covered frame shapes needs checking when the `Call` kernel is stated.
12. Citations to Rust files that do not exist or point to the wrong file:
    `Spec/Assumptions/Pairing.lean:41` cites `curves/src/bls12_381/scalar.rs` (absent;
    the scalar field is `fq.rs`), and `test/conformance/Conformance/Bls12_381.lean` cites
    `fq.rs` for the BASE field, which in this repository is `fp.rs` (`fq.rs` is the scalar
    field). Line citations into `proofs/solidity-verifier/` are stale after `46d28d2`
    (§4).
13. Layering against PLAN §5.3: `Reference` files import `Spec/Assumptions`
    (`Exec/Accumulator` and `Theory/Degrees` import `Assumptions.Pairing`;
    `Exec/Accumulator`, `Exec/TranscriptLog` and `Calldata/Codec` import
    `Assumptions.Codec`), and `Spec/Assumptions/{Pairing,Eip2537,TwoAdicity}` import
    `Reference/Exec`. `Pairing` (the constants `r` and `pBase`) and `Codec` (`G1CodecLaws`)
    behave like Reference-level files. No file imports the Yul semantics.
14. `Common/Except.lean`'s header (`:1-20`) describes a use in `LoweringV2`, which is not
    here; the module is imported by nothing.
15. `Calldata/Codec.lean:1820`: `set_option maxHeartbeats 2000000` on
    `calldata_roundtrip` (ten times the default).

### Added after the inventory (2026-12-21)

The definition-by-definition comparison with the Rust is in `port-audit.md` (2026-12-21).
Its findings F1 to F12 are not repeated here.

Found while stating the verdict. Listed, not fixed, unless noted.

- `Exec/Accumulator.lean`, `fixedBases`: the entry for `-G` is `(1 : G₁)⁻¹`, the identity. Rust
  stores the negated generator (`circuits/src/verifier/mod.rs:119`). `KzgAcc.check` with this
  table ignores a tail scalar on `-G`. `AccumulatorVerdict.lean` defines `selfVkFixedBases`
  with `P.g₁⁻¹` and does not use the port's table. A docstring note marks the defect.
- `Exec/Accumulator.lean`, `pointWords`, `loadAccPoint`, `decodeAcc`: the point-pair layout has
  a flag word per point (10 words). The pin has 8 words and no flag
  (`proofs/solidity-verifier/src/api.rs:91`, `:120-145`).
- `Exec/Accumulator.lean`, `alphaOf`: the preimage includes the key digest (0x240 bytes). The
  pin hashes the tag and four points (0x220 bytes).
- `Calldata/Codec.lean:3091`, `repack_spec_of_decodeRust`: the docstring says "NOW PROVED"; the
  theorem takes `hsched` (the verifier's read schedule is the layout's) as a hypothesis, and no
  proof of it exists in the tree.
- `Exec/NativeIffMsgs.lean`: the docstring of `verifyNative_iff_msgs_codec` refers to
  `Statements.lean:68` and `Obligations.lean`, which do not exist in this project.
- `Exec/TranscriptLog.lean`, `decodeRust_recorded`: takes two hypotheses that follow from a
  third. Harmless.

## 12. Conformance

`lake exe midfall-conformance <bundle>` (also built by `lake build`). It replays the
Fiat-Shamir transcript of an exported Rust run: it decodes every proof read with the
port's codecs, recomputes every absorb and squeeze, and compares them and the 46 final
MSM terms with the Rust trace. It does not run `verifyNative` (there is no executable
pairing; `Replay.lean:17-28`).

| Bundle | Result |
|---|---|
| `corpus/conformance/poseidon` | AGREED, 327 values compared (4 absorbs, 72 reads, 10 squeezes, 46 MSM terms), exit 0 |
| `corpus/conformance/poseidon-testsrs` | AGREED, 327 values compared, exit 0 |
| `corpus/conformance/ivc` | not a replay bundle (generator inputs and `.sol` files only; no `instances.json`, `proof.bin`, `trace.json`); the runner stops with "no such file", exit 1 |

The traces were exported at the earlier project's pin; they were not re-exported from
this worktree's Rust.
