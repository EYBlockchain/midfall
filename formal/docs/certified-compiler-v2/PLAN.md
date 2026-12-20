# Certified verifier compiler: plan

Status: **proposed**, revised 2026-12-13 after a design review. Base: `formal/baseline` at
`e4a2f045` plus the working tree. The formal contract is in [SPEC.md](SPEC.md). This file records
the decisions, the assessment of the existing code, prior art, and the order of work.

## Goal in one sentence

For every supported verifying key, a Lean-proved compiler emits verifier source code such that,
for every proof and public input, the Lean verifier accepts **iff** the emitted contract returns
`true`. The claim is proved on the exact source text, not on bytecode.

## Decision record

Settled in design interviews on 2026-12-12 (Q) and 2026-12-13 (G). Each line is the user's answer.
Rows marked *superseded* stay for the record.

| # | Question | Decision |
|---|---|---|
| Q1 | Certify the Rust-shaped output, or build anew? | **New proof-first pipeline** ("clean mode"). |
| Q1a | Keep a legacy-compatible output? | **Yes, "compat mode"**: byte-identical to today's generator. |
| Q1b | What does compat guarantee? | Byte identity **plus a conditional proof** against the reference. |
| Q1c | How is compat proved? | **Per-build validator**, proved sound once, checked against the clean IR. |
| Q2 | Clean mode source language | **`.yul`**: the whole contract in Yul, same ABI. |
| Q3 | Reference | **Exactly `verifyNative`**, including degenerate challenges. No side conditions in clean mode. |
| Q4 | Generic or per-build (clean)? | **Generic theorem** over the supported class. |
| Q5 | Where does the proof stop? | **At the emitted source text.** Clean: exact `.yul`. Compat: exact `.sol` with a formal model of its Solidity shell. solc is trusted. No bytecode stage. |
| Q6 | Curve | *Superseded by G4.* Was: abstract in v1, EthLib in v2. |
| Q7 | Algorithm → program | **Write once, interpret twice.** Refined in review: a first-order SSA builder; Theorem A still bridges it to `verifyMsgs`. |
| Q8 | Quotient evaluation | **Verified QVM in clean v1.** Reconfirmed by G3. |
| Q9 | Deployment shape (clean) | **Keep the verifier + VK contract scheme.** |
| Q10 | v1 circuit class | Accumulator in v1. *Target circuit corrected by G1.* |
| Q11 | Existing work | **Freeze the old lowering proofs and harvest the proved libraries.** New docs (this folder). Codex draft untouched, superseded here. |
| Q12 | First milestone | **Thin vertical slice** through every stage. |
| Q13 | Accumulator reference | **Rust's two separate checks**; clean mode makes two pairing calls. Compat lists `AlphaCollision` as an exclusion. |
| G1 | Which accumulator circuit is the v1 target? | **The IVC decider** (current generator, `fixtures/conformance/ivc`), with Poseidon as the no-accumulator witness. The deployed Sepolia Moonlight wrap is out of scope. |
| G2 | Compat for the IVC decider, which the generator builds with an external evaluator | **Force embedded QVM**: compat runs the generator with the embedded-QVM flag (two contracts). `ExternalPinned` is out of scope. |
| G3 | Clean quotient, given the external evaluator saves ~0.9M gas | **QVM for v1.** A verified straight-line evaluator contract comes later as a gas optimization. |
| G4 | v1 rests on an uninhabited `Eip2537.Holds` | **EthLib instance in v1**, as a parallel track from M0. Discharging `Holds` for it is a release gate. |
| G5 | solc optimizer | **On, and trusted.** Each release checks optimized and unoptimized builds agree on the corpus. |

Consequences, not asked separately:

- **Gas.** Gas is a bytecode property, so it is **measured, not proved**. Soundness holds for
  every gas oracle. Completeness assumes that each precompile call receives its literal gas
  argument, and we prove that literal covers the precompile's price on every supported fork.
- **Compat coverage.** Compat is a validated compiler: generate, then validate, fail closed. Its
  soundness theorem is generic, but it has **no coverage theorem**. An input the validator cannot
  handle gets no compat build.

## Review log (2026-12-13)

Issues found when grilling the first version of the design, and how each was resolved.

| # | Issue | Resolution |
|---|---|---|
| R1 | The v1 target "Moonlight wrap" is not buildable. The Sepolia contract came from an older generator; its 8-word accumulator (offset 11, 19 instances) fits neither layout of the current generator and Lean reference (10 or 12 words); and no VK, constraint system or proof was exported. | G1: target the IVC decider. |
| R2 | The current generator builds the IVC decider as three contracts (`ExternalPinned`, a 9,656-byte straight-line evaluator). The spec assumed two contracts. | G2 (compat: embedded QVM), G3 (clean: QVM). |
| R3 | `Eip2537.Holds` has no inhabitant in the tree, and an earlier version was proved empty (R-63). A v1 theorem resting on it could be vacuous, and the "closed witness" gate was unattainable. | G4: EthLib instance in v1. |
| R4 | The meaning of "not the optimised bytecode" was ambiguous. | G5. |
| R5 | The call theorem only covered the world right after deployment. | SPEC 5.1: `Linked` worlds plus persistence. |
| R6 | "Any other VK address makes the constructor revert" is false without collision resistance. | SPEC 5.1: an iff on size and hash; calls quantified over `Linked`, which pins bytes. |
| R7 | Exact equivalence requires exact point validation. EIP-2537 G1ADD skips the subgroup check. | SPEC stage D: a per-read proof obligation. |
| R8 | `ifZero` was too narrow, and nobody had audited the verifier's runtime-value branches. | SPEC stage A: `ifEq` plus a mandatory audit at the start of M2. |
| R9 | Gas literals depend on the fork (modexp repricing, EIP-7883). | SPEC stage D: price proved on every supported fork. |
| R10 | The compat validator assumed legacy and clean compute the same intermediates. They don't: products vs inverses, Lagrange root rejection, static partition, α-batching. | SPEC 6.3: cuts, divergence certificates tied to exclusions, structural QVM comparison. |
| R11 | Q7 oversold "one copy of the algorithm". The evaluator and code generator share one program, but Theorem A is still a two-program proof. A higher-order embedding would also need parametricity. | SPEC stage A: first-order SSA builder; Theorem A named as the largest proof. |
| R12 | Embedded QVM for the IVC decider was never measured against EIP-170, and the Lean port's byte identity was only checked for the external-evaluator render. | M0 gates. |

## Can the existing code be repaired?

**The reference and the tooling, yes. The proof architecture, no.**

What is there (working tree, `formal/`):

| Layer | Size | State |
|---|---:|---|
| Lean verifier `Halo2/Exec` (`verifyNative`, `verifyMsgs`) | ~17.8k lines | Usable as the reference, unchanged |
| Generator port `Generator/` (Askama-faithful text output) | ~62k lines | Golden-tested against Rust; becomes compat mode's generator |
| Lowering proofs: `Lowering`, `LoweringV2`, `LoweringV3`, `LoweringW` | ~163k lines | 87 registered `sorry`s ([SORRY.md](../../SORRY.md)), including every core row |
| Yul semantics (vendored powdr fork) and WP engine `Yul/` | ~15.7k lines plus vendor | Reusable |

Why the lowering proofs don't converge:

1. **They prove a text artifact after the fact.** The generator prints text first. An AST twin
   must agree with it token for token (`codegenAgrees`). The quotient numerator is obtained by
   **parsing the generator's own printed lines** (OBJ.2 in
   [Program.lean](../../Midfall/LoweringV2/Program.lean)).
2. **The core proofs are monolithic symbolic executions of concrete generated blocks.** They are
   not proofs of reusable lowering rules. `tp_computes` is still open in a 14.5k-line
   `TranscriptRows.lean`. The Lagrange, quotient and PCS rows and all four `block_live_case_*`
   rows are also open.
3. **The statement was never exact.** The legacy contract provably disagrees with the reference
   in four places:
   - zero lookup denominators: `SoundSide`;
   - roots of unity: `CompleteSide`;
   - x = 0, where `kzgPartitionBridge_false_at_x0` proves the partitions differ;
   - α-batching in accumulator mode: `AlphaCollision`.
4. **Four generations of statements** (V1, V2, V3, W) coexist, with frozen files, falsifiers and
   re-hashes. Each repair reopens the composition.

The new design removes these problems for clean mode:

- the program is derived from a proved twin of the reference, so degenerate cases match by
  construction;
- each lowering rule is proved once;
- the text comes from a printer with a proved parser round trip.

Compat mode keeps the legacy bytes and confines the four disagreements to a named exclusion
catalogue checked per build.

### Harvest (reuse as is, after audit)

| Asset | Use |
|---|---|
| [`Halo2/Exec`](../../Midfall/Halo2/Exec) | The reference. Not modified. |
| [`vendor/yul-semantics`](../../vendor/yul-semantics) | Big-step semantics, objects, `loadimmutable`/`setimmutable`, `extcodecopy`/`extcodehash`, `staticcall`, interpreter adequacy (`EVM.run_adequacy`) |
| [`Yul/Wp*.lean`](../../Midfall/Yul/Wp.lean), [`LoopRule`](../../Midfall/Yul/LoopRule.lean), [`Word`](../../Midfall/Yul/Word.lean), [`WpTac`](../../Midfall/Yul/WpTac.lean) | Proving the emission rules once, plus the QVM loop |
| [`Yul/Externals.lean`](../../Midfall/Yul/Externals.lean), [`Assumptions/Eip2537.lean`](../../Midfall/Assumptions/Eip2537.lean) | Precompile models and the hypothesis that the EthLib track discharges |
| [`Lowering/Calldata.lean`](../../Midfall/Lowering/Calldata.lean), `calldataOfV3` | Calldata decoder and encoder; the format stays unchanged |
| [`Lowering/YulParse.lean`](../../Midfall/Lowering/YulParse.lean) | Total token parser, the basis of the strict `.yul` parser |
| `LoweringV3/ModexpGeneral`, `BatchInvert`, `ScalarInv` | Inversion algebra and the modexp call. Audit what is sorry-free first. |
| `Lowering/Accumulator.lean`, `Halo2/Exec/Accumulator.lean`, `LoweringV3/Widening.lean` (`AccShape`, `decodeAcc`, `KzgAcc.check`, `AlphaCollision`, `batched_complete`) | Accumulator reference, plus compat's `alphaCollision` divergence lemma |
| `Lowering/Qvm.lean`, `Generator/Quotient/VmReference.lean`, `VmValidator.lean` | QVM reference semantics and decoding, for the interpreter proof and compat's program check |
| `Compiler/Transport.lean`, `Compiler/QuotientFold.lean` (Codex, untracked) | Transport reduction and fold equivalence. Harvest once committed. |
| `Generator/` | Compat mode's generator and a differential oracle |

**Freeze:** `Lowering/Obligations`, `Partials`, `LoweringV2/*`, `LoweringV3/*Rows`,
`Composition*`, `Totality`, `BlockLive`, `GeneratorTheorem`, `LoweringW`. They stay in the
build as history. They get no new work, and nothing in `Midfall/Cert/` imports them except
through the harvested definitions above.

## Prior art (surveyed 2026-12-12)

No formal verification of any halo2, PLONK or KZG Solidity verifier, or of a verifier
*generator*, turned up in Lean, Rocq or Isabelle. The closest is an EasyCrypt "honest
implementation" proof of ZKsync's Yul verifier (2025), with no repository.

| Project | Revision | Fit |
|---|---|---|
| [ethereum/EthLib](https://github.com/ethereum/EthLib) | `8529ce4`, Lean 4.36, CC0 | **v1 dependency (G4).** Proved EIP-2537 (`g1Msm_eq_ok_iff` with subgroup check, `bls12G1Add_eq_ok_iff`, `bls12Pairing_eq_one_iff`), pairing bilinearity, `modexp_eq_ok_iff`, `keccak256_eq`. No STATICCALL-to-precompile rule. |
| [powdr-labs/yul-semantics](https://github.com/powdr-labs/yul-semantics) | `c9914c1`, Lean 4.33 | Already vendored (bumped to 4.35; must reach 4.36). Unchanged upstream. |
| [powdr-labs/yul-compiler](https://github.com/powdr-labs/yul-compiler) / [evm-semantics](https://github.com/powdr-labs/evm-semantics) | `330923e` / `2f8714d` | Verified Yul→EVM. **Not used**: Q5 stops at source. Its BLS MSM/pairing model still omits the subgroup check. |
| [lefterislazar/EVMLean](https://github.com/lefterislazar/EVMLean) | `771bd5b`, Lean 4.36 | EVM tested against the execution-spec tests, with subgroup-checked BLS. Differential oracle for the Yul semantics and gate 2. |
| [argotorg/EquiVM](https://github.com/argotorg/EquiVM) | `6ca0dfa`, Lean 4.29 | Bytecode-refinement proofs on solc output. The pattern to follow if a bytecode stage is ever added. |
| [paradigmxyz/solidus](https://github.com/paradigmxyz/solidus) | `32c7cdb`, Lean 4.28 | Checked compiler from solc's optimized IR. Pattern only. |
| [lfglabs-dev/verity](https://github.com/lfglabs-dev/verity) | `6a891dc` | Trusts solc (`TRUST_ASSUMPTIONS.md`). Pattern for trust documentation only. |
| [Verified-zkEVM/ArkLib](https://github.com/Verified-zkEVM/ArkLib) | `9863da8` | Already a dependency; must co-resolve on 4.36. Only relevant if a *soundness* claim is added later. |
| CompCert [allocation validator](https://github.com/AbsInt/CompCert/blob/71262a2fb1b7e6c586cdb8cb084467d48ebced1d/backend/Allocation.v) | n/a | Design pattern for compat's validator: untrusted hints, checked correspondence. |
| Lean core `mvcgen` / `Std.Do`, `grind`, `bv_decide`; LNSym (`9dbef10`, its experimental `vcgen`) | Lean 4.35 | Candidates for automating stage-A and stage-D obligations. Evaluate in M1. |

## Milestones

Each milestone ends with a **closed** proof (no `sorry`, audited axioms) or an explicit, recorded
failure. Calendar estimates wait for the cost measurements of M1.

| ID | Deliverable | Exit evidence |
|---|---|---|
| **M0** Setup and feasibility gates | <ul><li>`Midfall/Cert/` namespace; audit script for `Cert.*` roots; freeze list enforced. Codex session stopped or redirected. `Transport`/`QuotientFold` committed or re-derived.</li><li>**Fixtures:** export a proof and instances for the IVC decider (production SRS, as in `build.json`).</li><li>**Size gate (G2/G3):** build the IVC decider with embedded QVM using the pinned solc and flags; record verifier and VK runtime sizes against 24,576 B.</li><li>**Port gate (G2):** whole-file golden test of the Lean port against Rust for the embedded-QVM IVC render.</li><li>**Toolchain probe (G4):** confirm Midfall, the vendored Yul semantics, ArkLib, Mathlib and EthLib co-resolve on Lean 4.36.</li></ul> | <ul><li>CI fails on `sorryAx` or extra axioms in any `Cert.*` root.</li><li>An IVC decider proof is accepted by `verifyNative`.</li><li>Both contracts are ≤ 24,576 B, **or** G2/G3 are reopened.</li><li>Golden test green, **or** the port gap is listed and scheduled.</li><li>Co-resolving manifest, **or** a recorded blocker.</li></ul> |
| **M1** Vertical slice | Operations `readG1` (with validation), `readFr`, `squeeze`, `mul`, `inv0` (via modexp 0x05), one `msm` (0x0c), one QVM instruction, the ABI shape guard and dispatcher. Each goes through stages A–E with **generic** proofs for that sub-language. | <ul><li>`slice_correct` closed.</li><li>A toy program compiles to `.yul`, builds with the pinned solc (optimized and unoptimized), runs on a local EVM and agrees with `Cert.eval`.</li><li>**Measurements:** proof lines and hours per operation, and the incremental cost of a second operation of the same kind. Decide whether proof automation (`mvcgen`, `grind`) pays off.</li></ul> |
| **C1** Curve track (parallel from M0) | Lean 4.36 bump. EthLib BLS12-381 instance of `AdmissiblePairing`/`PrimeOrderWith`. `Eip2537.Holds`, `G1CodecLawsV3` and `KeccakFaithful` proved for it. | All three closed for the instance, **or** a vacuity finding with a repaired clause. **Gates M7.** |
| **M2** Algorithm | <ol><li>Audit of every runtime-value branch and failure in `verifyMsgs`.</li><li>Full `Cert.verifierProg` for the v1 class: transcript, Lagrange, permutation, lookups, trash, quotient buckets, linearization, multi-open with `ifEq x 0`, accumulator decode, two pairing checks.</li></ol> | <ul><li>**Theorem A** closed for all supported `I`.</li><li>Computational agreement with `verifyMsgs` on Poseidon and the IVC decider, including forced x = 0 and xⁿ = 1 traces.</li></ul> |
| **M3** Transport | `AcceptedWire` from the native read schedule. `transport` and `preimage`. | Closed, with no successful-encoding hypothesis. |
| **M4** IR passes | SSA lowering, batch inversion, the `qcompile` expression → QVM compiler, the QVM program codec, the QVM interpreter proof (shared with compat). | <ul><li>Each pass's preservation theorem closed.</li><li>The IVC decider's QVM program decodes and evaluates to the same buckets as `Cert.eval`.</li></ul> |
| **M5** Yul emission | Layout, one emission rule per IR instruction (including the point-validation obligation), VK object and constructor guard, verifier constructor, dispatcher and getters, forbidden-opcode scan, literal gas with per-fork price proofs. | SPEC 5.1 and 5.2 closed. |
| **M6** Text | Printer, strict parser, round trip. | <ul><li>`parseObjects (print O) = some O`.</li><li>Differential: solc `--strict-assembly` accepts every emitted file; our interpreter, EVMLean and the EVM agree on the corpus.</li><li>IVC decider runtime ≤ 24,576 B, or a recorded size failure with its cause.</li></ul> |
| **M7** Clean v1 release | Headline (SPEC 5.3) and coverage (5.4), instantiated with C1. Release gates 1–4. | Manifest published. Poseidon and IVC decider gates pass. |
| **M8** Compat | `Legacy.parseSol`, `shellSem`, the validator (cuts, divergence-lemma library, QVM check), the exclusion catalogue, Theorem C. | <ul><li>Theorem C closed.</li><li>The Poseidon and IVC decider compat builds validate.</li><li>Their recorded exclusions are a subset of the catalogue.</li><li>Differential agreement with clean mode outside it.</li></ul> |

**Dependencies.**

- C1 runs in parallel from M0 and gates M7.
- M2 and M3 can run in parallel after M1.
- M4 needs M2.
- M5 needs M1's rules and M4.
- M8 needs M4 (IR, QVM interpreter) and the M5 emission rules, but not M6.

## Risks, with the earliest point each is tested

1. **Size of Theorem A.** `verifyMsgs` is ~18k lines of Rust-shaped Lean. `verifierProg` should
   mirror it module by module, so that each equality proof is local.
   *Tested in M2's first module (transcript). If one module costs more than M1 predicts,
   re-plan.*
2. **Exactness costs code size.** The `ifEq x 0` branch duplicates the PCS section. Two pairing
   calls, point validation and inverse guards add code. Mitigation: emit the x = 0 path as a
   compact loop, since it is never taken honestly. *Tested at M6's size check, and estimated
   earlier from the M5 rule sizes.*
3. **Embedded QVM may not fit the IVC decider.** Today's production build uses an external
   evaluator. *Tested at M0's size gate. If it fails, reopen G2 and G3.*
4. **`AcceptedWire`.** Data-dependent reads were the "D1 blocker" in the old plan. *Tested in M3.*
5. **`Holds` may be unprovable as stated** (precedent: R-63). *Tested in C1, which gates M7.*
6. **Model fidelity.** This covers the Yul semantics versus solc in both modes, and `shellSem`
   versus solc in compat. Mitigation: a restricted grammar, interpreter adequacy, and
   differential runs against solc, EVMLean and the EVM. *Continuous from M1.*
7. **Validator scale and divergence (compat).** The legacy computation diverges from the
   reference in four regions, and each needs a proved divergence lemma. Expect compat to cost a
   significant fraction of the clean pipeline. *Tested on the first diverging region (lookups) in
   M8.*
8. **Gas.** Clean mode adds about 100k gas for the second pairing, plus point validation and
   guards. QVM quotient evaluation is about 1M gas, against about 0.12M with today's external
   evaluator. These are measured and reported, never proved.
9. **Toolchain.** The bump to 4.36 touches every dependency at once. *Probed in M0, done in C1.*

## What this replaces

The Codex draft ([`../CERTIFIED-COMPILER.md`](../CERTIFIED-COMPILER.md),
[`../certified-compiler/`](../certified-compiler/), untracked) proposes:

- keeping the ported generator as the certified one;
- certifying solc's optimized bytecode by translation validation;
- supporting both quotient modes, with Poseidon as the first target.

Decisions Q1, Q5, Q8, G1 and G4 supersede those points. Its spec sections on observations,
calldata facts, precompile refinement and release manifests remain useful references; SPEC.md
adopts their substance where it is consistent. Its Lean prototypes (`Midfall/Compiler/*`) are
harvest candidates (M0).
