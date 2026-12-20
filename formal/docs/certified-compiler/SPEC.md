# Specification of the certified verifier compiler

**The final certificate covers the exact Solidity verifier, verifying key
and any external quotient evaluator, including all embedded Yul.**
The base and [M9 IVC profiles](IVC.md) are required. For each supported
configuration the repaired Rust and Lean 4
generators must also emit the [same sources modulo comments and formatting](#10-rust-and-lean-source-parity).
Both requirements are mandatory. Verification ends at source execution.
Compiling these files for use on a chain requires trusting `solc`, linking,
deployment and the execution platform. These steps and gas analysis are
outside the certificate. No EVM bytecode or chain evidence is required.

This is the release contract for the [implementation plan](EXECUTION.md).
The formulas are targets in Lean-style notation. See the [proof register](PROGRESS.md)
for completed results and remaining obligations.

## 1. Identity and supported inputs

A certificate refers to one `profile`, one logical input `I`, a quotient
`mode`, an evaluator placement and a result `A` containing the exact source
bundle. The [two lowerings](QUOTIENTS.md) and [M9 matrix](IVC.md#1-supported-builds)
are normative. The formulas below describe the base case. Apply the
[M9 reference and theorem](IVC.md#2-exact-equivalence-claim) to accumulator
builds and the evaluator obligations to every external build.

Use a canonical, versioned encoding with explicit lengths, integer widths,
endianness, enum tags and exact byte consumption. Reject noncanonical,
truncated, trailing and unknown encodings. Bind the decoder to the Lean
value by a theorem. If the caller supplies a Lean value directly, the
theorem starts at that value and makes no file-import claim.

**Reference.** Pin [`Halo2.verifyNative`](../../Midfall/Halo2/Exec/Native.lean#L221)
at `e4a2f045556218f24848a935c125a9a2f1d714df` with
[`Features.solidity`](../../Midfall/Halo2/Exec/Features.lean), real Keccak,
the chosen BLS12-381 implementation, the VK from the input, and
`ParamsVerifierKZG.ofParams I.srs.g2 I.srs.sG2`. A reference success is
exactly `.ok ()`. All modeled `Fault` values, including `.panic`, are
nonacceptance. This is a theorem about Lean definitions. It makes no
assertion about process crashes, compiler extraction, or the Rust binary.

**Base profile.** Use the [`GenInput`](../../Midfall/Generator/Certified.lean#L72)
and [`SupportedInput`](../../Midfall/Generator/Certified.lean#L317)
vocabulary, with the following separation.

- Fix the scalar modulus, field representation, delta, challenge truncation
  to 16 bytes, point encoders/decoders, group operations, pairing and hash.
  Prove their laws once. Configuration cannot inject arbitrary Lean
  functions or strings. Enforce the exact feature bits
  `(true, true, false, false)` in the order committed instances,
  truncated challenges, outer fewer point sets, outer single H commitment.
  Record the runtime point-set flag.
- One proof, two instance columns, one committed identity column and one
  public column of `cfg.numInstances` scalars. Require the supported
  single-phase shape, no circuit challenges, nonempty advice, no rotated
  instance queries, a well-formed key and compatible quotient limb count.
  Require the domain equations, exact root order and VK point conditions
  of `SupportedInput`. Check any additional shape restriction explicitly.
- Production flags, separate VK, inline quotient evaluation, no accumulator,
  instrumentation or external evaluator. Support `vm` (default) and
  `direct` (from `quotient-hybrid`). Bind the requested mode to its
  own plan, VK and code. No implicit mode switch. Derive the feature stamp and
  numeric Solidity constants canonically. Parse failures, unsupported
  features and narrowing overflows are compile errors.
- Validate the SRS data used to produce the key, dimensions, required
  points and configuration. Tie the VK payload, SRS identity and native
  parameters to these same values. Distinguish a test setup from a
  ceremony setup in the profile. A generator consistency check does not
  establish the trustworthiness of a ceremony.
- Prove or check input and derived bounds. These include `k < 64`,
  `numInstances < 2^64`, word/address conversions, plan counts, region sizes,
  the VM stack or Direct scratch requirements for the selected mode,
  and `proofEnd + 32 + 32 * numInstances < 2^36`.
  Keep the bounds required by the source memory and VK data model.
  Bounds involving the generated result belong inside the compiler.

**M9 profile.** Retain the shared checks. Replace the accumulator and
placement restrictions with checked point-and-scalar encoding, shared
KZG parameters and the combinations in [I0](IVC.md#i0-profile-and-reference).
Bind the IVC and decider setups, accumulator offset, packing, evaluator
frame, expected length and hash where applicable. Require F2 with a
nontrivial accumulator under both pinned QVM and inline Direct.

Separate fixed mathematical laws (`BackendLaws`), actual supported inputs
(`InputOK`), and successful output checks (`OutputOK`). A generic theorem
may take `BackendLaws` explicitly. A concrete release either instantiates
them with proofs or labels each remaining law as trusted. Neither
`InputOK` nor the environment may mention the desired acceptance result.

## 2. Compiler API and evidence

Build the release API on the existing [checked interface](../../Midfall/Compiler/Solidity.lean)
and [repaired emitter](../../Midfall/Compiler/Stamp.lean#L38).
`Release.compile` and `Release.checkFiles` below are target names.
Bind the artifact to the final `b.stamped I` bytes returned via
`Solidity.stamp`, or a proved successor that includes the same repairs.
The intermediate `Solidity.compile` output alone cannot pass release.
For inline builds `files` is the ordered pair of UTF-8 byte arrays,
verifier first and VK second. For external QVM, extend these APIs to the
typed triple in [I2](IVC.md#i2-generate-and-bind-every-file). Reject
missing, extra and swapped files. `fuel` bounds the checker.
Exhaustion, unsupported constructs,
parser errors and inconclusive validation must never produce a certificate.

```text
Release.compile    : Nat → Input → Mode → Option Artifact
Release.checkFiles : Nat → Input → Mode → (Bytes × Bytes) → Bool

∀ fuel I mode A, Release.compile fuel I mode = some A →
  InputOK profile I ∧ Provenance I mode A ∧ ValidFor I mode A ∧
  SourceCorrect I mode A

∀ fuel I mode files, Release.checkFiles fuel I mode files = true →
  ∃ A, Release.compile fuel I mode = some A ∧ A.files = files ∧
       SourceCorrect I mode A
```

The profile fixes the mathematical and external operation laws. Prove
these implications generically for every supported circuit. A file
consumer that reads serialized input must also bind it to `I` as in
section 1. The existing `compile_ok` and `checkFiles_iff` establish
generation and file identity. Prove the additional semantic conclusion
by interpreting the parsed pair as described in sections 4–8. Section 10
adds a separate check for the actual Rust files. Retain exact byte equality
for the files bound to each individual run.

`ValidFor` is the mode-indexed `OutputOK` in the [quotient interface](QUOTIENTS.md#3-compiler-interface).
For the initial V3 QVM implementation, `Provenance` exhibits a single `o`
with `Certified.generate I = .ok o` and `R = renderOf I o`. Require
`ValidV3 R` and all additional invariants needed by the lowering as
**conclusions**. The two intermediate source byte arrays are the UTF-8 results of
`renderHalo2Verifier (rootCtxOfVerifier o.out.model) (partsOf o.out.model)`
and `renderHalo2VerifyingKey o.out.plan.vk`. Direct must exhibit its own
complete run from the same `I`, deriving its table, the VK via
`generateVkDirect`, the bound Direct plan and both files. It must prove
the shared invariants without `ValidV3`. Extend `Provenance` through
every repair and final rendering step. Bind the parsed, repaired sources
and their proofs to this same run.

### Required compilation coverage

R1 requires **both** correctness for every successful run and a proof
that the final Lean compiler succeeds for every advertised input. Keep
the API partial so unsupported requests and insufficient budgets can
fail safely. A conditional correctness theorem or a measured success
rate alone leaves R1 open.

Freeze `Advertised t I` before measuring coverage. Here `t` selects a
[required target and placement](IVC.md#1-supported-builds), including
Direct options. `I` contains the circuit, canonical input data, setup
format and accumulator configuration. Define the predicate from section 1,
the mathematical setup equations, the supported constraint language,
input dimensions, explicit resource bounds derived from those dimensions,
and legal options and pins. Version its clauses and prove the input
recognizer reflects them, separating any mathematical setup evidence.
The predicate cannot depend on a planner, successful generation, an
output property, checker, parity result, accepted proof or fixture list.
Prove that the shared domain includes the required circuits. A refusal
inside the frozen domain is an open defect. Any domain change requires a
reviewed specification change and a report of lost coverage.

Use the following schematic target for each required cell, including
both setup formats where supported. `job` serializes the input with the
requested options and a computable budget. `Bound` ties the receipt,
provenance, mode, plan, file roles and bytes to this one build. `Proviso`
is the [setup condition](../../Midfall/Compiler/Codegen/Input.lean)
derived from the mathematical setup equations. It cannot be added to
`Advertised` as a shortcut.

```text
∀ t I, Advertised t I →
  let n := budget t I
  let j := job n t I
  ∃ a b, Generate n I t = some a ∧ Issue j = some b ∧
    CheckFiles n I t a.files = true ∧ CheckReceipt j b = true ∧
    Denotes j I ∧ Proviso j ∧ Bound j I t a b
```

Instantiate the inline base case with [`Codegen.generate`](../../Midfall/Compiler/Codegen/Build.lean)
and [`Job.issue` and `Receipt.check`](../../Midfall/Compiler/Codegen/Receipt.lean).
Use [`Decider.generate` and `Decider.check`](../../Midfall/Compiler/Decider/Compile.lean)
and the corresponding widened receipt for M9. Prove the result for the
exact budget the consumer uses. Claim success for larger budgets only
after proving monotonicity. Derive the source theorem on this domain
without a success premise. On shared inputs derive cross-mode agreement
without assuming either build exists. Compilation coverage includes keys
for which no accepting proof exists.

### Kernel-checked non-vacuity

For every required cell export a **closed Lean theorem** for a named
request. Its conclusions must jointly exhibit the following facts.

1. The input satisfies `Advertised`. The canonical bytes denote it. The
   final generation, issue, file and receipt checks above succeed for
   the exact released files. Prove setup and backend obligations for
   this instance, including any evaluator binding.
2. The generated constructors initialize one source context `C`.
   Exhibit two distinct in-scope calls obtained by successful encoding
   of correctly shaped native inputs on this build. Prove acceptance
   of one and rejection of the other against the independent reference.
3. For each call prove `∃! o, Run(A,C,cd,o)` and classify that unique
   observation. The positive returns exactly ABI `true`. The negative
   halts without committing effects. Both preserve the world. Use
   [section 4](#4-source-execution-and-equivalence) to derive these
   results. An encoding error or a missing run cannot witness rejection.

Use fixed concrete inputs and close all hypotheses, including generation
and setup. An existential over an unconstrained profile, a theorem taking
successful compilation as a premise, `#eval` output, and a proof only
about an intermediate plan each leave this gate open. Separate these
existence proofs from the universal coverage theorem. Apply the same
observations to the independently emitted Rust files by section 10.

## 3. Two acceptance interfaces

The following `N` and `D` apply without an accumulator. For accumulator builds use
`Nacc` and `Dacc` from [the IVC contract](IVC.md#2-exact-equivalence-claim)
throughout the native and raw-byte statements, including transport and
failure. Preserve the original `verifyNative` theorem for the base case.

Fix `I, A, R` as above. In the following definitions the VK, environment,
features, parameters, layout and codecs are all derived from that same
input and result.

```text
N(I, π, u)  := verifyNative E Features.solidity params vk u π = .ok ()
Enc(R, π,u) := LoweringV3.calldataOfV3 R π u
D(R, cd)    := LoweringV2.LeanAccepts R keccak256 cd
```

`π` is arbitrary compressed proof bytes. `u` is an array of field elements.
[`calldataOfV3`](../../Midfall/LoweringV3/Statements.lean#L142) repacks once.
[`D`](../../Midfall/LoweringV2/Statements.lean#L1177) existentially decodes
the strict ABI and instance words and checks `verifyMsgs` on the messages.
Use the actual byte decoder, including its notion of canonicality.
In particular, [`decodeCalldata`](../../Midfall/Lowering/Calldata.lean#L332)
requires the following facts, where `m` is the configured instance count.

| Offset (bytes) | Required input |
|---|---|
| `0` | `0x1e8e1e13`, the first four bytes of Keccak of `verifyProof(bytes,uint256[])` |
| `4`, `36` | Big-endian 32-byte words `64` and `proofEnd − 4` |
| `68` | Exact repacked proof length `proofLen` |
| `100` | First proof slot. All point/scalar reads must succeed and the cursor must finish at `proofEnd = 100 + proofLen`. |
| `proofEnd` | Word `m`, followed by `m` canonical Fr words. End of input exactly `proofEnd + 32 + 32*m`. |

Prove the *transport theorem* independently of Solidity.

```text
∀ π u, u.size = m →
  (N(I,π,u) ↔ ∃ cd, Enc(R,π,u) = .ok cd ∧ D(R,cd))
```

The [checked transport lemmas](../../Midfall/Compiler/Transport.lean) reduce this theorem to
`AcceptedWire R` given `WireFacts R` and `G1CodecLaws R.E.g1`.
`AcceptedWire` means the planned compressed-wire decoder succeeds on
every accepted proof with the right arity. The five facts in `WireFacts`
pin a field bound, start offset, length, end and word-sized calldata.
`wireFacts_of_validV3` supplies these for the VM case. Prove them on
the Direct planner too. `same_calls` proves equality of calldata and
strict acceptance once the two planners establish `SameInterface`.

Native success must imply successful encoding. One sufficient proof starts
from native `prepare`, its recorded reads, transcript exhaustion and
`DualMSM.check`. Derive slot correspondence on that trace, prove point
and scalar serialization round trips, and recover the identical hash
preimages and challenges. For the reverse direction use successful
repacking, canonical decoding, replay and exhaustion. Conclude that
encoding failure rules out native success on the stated domain. The
current [`G1CodecLawsV3`](../../Midfall/LoweringV3/Statements.lean#L84)
identifies the extra laws over the body theorem.

Also require a native preimage for **every** raw acceptance. Under
`WireFacts` and `G1CodecLawsV3`, [`raw_iff_exists_native`](../../Midfall/Compiler/Transport.lean)
proves the following for arbitrary caller-supplied bytes.

```text
∀ cd, D(R,cd) ↔ ∃ π u, u.size = m ∧ Enc(R,π,u) = .ok cd ∧ N(I,π,u)
```

Serialize each decoded message at its compressed width. Show the planned
decoder reads it back, use the canonical instance words and recover the
original calldata byte for byte. This construction needs the encoder-first
compressed point law. It does **not** need `AcceptedWire`. It constructs
*some* native proof for an accepted call. It cannot show that the encoder
covers *every* accepted native proof. Both quantifier orders matter.
Treat mismatched public array lengths as API rejection. An extension of
the native theorem to those lengths requires showing that the reference
itself rejects them.

## 4. Source execution and equivalence

`SourceCorrect I mode A` requires the exact parsing and body correspondence
of section 5, the initialization and public interface of section 6, and
the following theorems. Define the operational semantics independently
of `N`, `D` and the outcome sought. It must execute the statements in
`A.files`, including the Solidity wrapper, both assembly regions and
the selected quotient implementation.

Fix any permitted source environment `E` with the external operation
model of section 8 and any legal VK address. Prove that the two source
constructors can initialize a verifier context `C` using the matching
key. Prove the claims below for **every** such initialized context.
`Run(A,C,cd,o)` means a complete source call on the original bytes,
starting with Solidity dispatch and fresh call memory. Keep the V3
scope of zero call value and `cd.size < 2^36` for `verifyProof`. Write
`Method(cd)` for that size bound and the four-byte verifier selector.
Include malformed arguments and calls outside the encoder's image.

- `Yes(o)` means a successful return of exactly the 32-byte big-endian
  word 1, no logs and unchanged externally visible state.
- `No(o)` means revert or specified exceptional rejection, with no
  committed effects. A stuck interpreter, exhausted proof search or
  missing external response is never a rejection. A successful empty
  return or ABI false satisfies neither observation.
- `SourceYes(A,C,cd)` requires `Method(cd)`, existence of a completed
  execution and `Yes` for every completed execution. Exact revert data
  is a separate claim.

```text
∀ cd, Method(cd) →
  (∃! o, Run(A,C,cd,o)) ∧
  (∀ o, Run(A,C,cd,o) →
    ((Yes(o) ∧ D(R,cd)) ∨ (No(o) ∧ ¬D(R,cd))))

∀ π u, u.size = m →
  (N(I,π,u) ↔ ∃ cd, Enc(R,π,u) = .ok cd ∧ SourceYes(A,C,cd))

∀ cd, SourceYes(A,C,cd) ↔
  ∃ π u, u.size = m ∧ Enc(R,π,u) = .ok cd ∧ N(I,π,u)
```

Prove termination on all in-scope paths, including loops and early
failure. Derive `SourceYes(A,C,cd) ↔ D(R,cd)` on method calls and
compose with **both** transport theorems of section 3. In the native
direction prove that every accepted proof can be encoded and that the
result has the selector and size above. Never assume encoding succeeded.
For the reverse direction start from caller-supplied bytes. Separately
prove the [cross-mode result](QUOTIENTS.md#6-release-theorem-and-tests)
using each artifact's own initialized context.

## 5. Source semantics and the body proof

Implement a closed grammar for the emitted subset and an independent
semantics for its constructs. Specify exact Solidity version, Unicode,
comments, whitespace, literal widths, checked versus modular arithmetic,
evaluation order, scoping and names. Include contracts, errors,
constructors, constants, immutables and getters, dynamic ABI inputs,
`require`, code size/hash access, assembly blocks and their results.
Reject everything else. An exact grammar for a finite family of templates
with typed holes is a reasonable first implementation.

Prove these properties in order.

1. `parseExact (emit s) = .ok s` up to a defined alpha-renaming relation,
   with no unconsumed input. Prove name resolution and builtin selection
   preserve evaluation. Integrate a strict numeral grammar and reject
   unknown constants, truncation, duplicate bindings and unresolved
   calls. A printer left inverse for an AST constructed by reparsing the
   same string is insufficient on its own.
2. Give each parsed construct an operational interpretation independent
   of `LeanAccepts`. Establish the wrapper's constructor, selector, ABI
   decoder and local-binding behavior. Prove that any pre-body rejection
   on a verifier call implies `¬D` and that every `D` call reaches the
   body. Derive the exact VK address used in the assembly.
3. Relate inlined constants, helper definitions, copy operations,
   transcript and proof slots and the selected quotient evaluator to
   the mode-specific body (`R.prog vkAddr 0` for V3). Prove the
   relation for **all** permitted VK addresses,
   including proper 160-bit address cleanup. The compiler's structural
   scans currently run at dummy addresses.
4. Prove the assembly memory contract, including Solidity's reserved
   prefix, free pointer, zero slot, fresh region, disjoint live intervals,
   bounds, terminal exits and scratch reuse. Validate every
   `assembly ("memory-safe")` annotation against its
   [Solidity obligations](https://docs.soliditylang.org/en/v0.8.30/assembly.html#memory-safety).
   A prologue side condition alone says nothing about later spills.
5. Use [`LoweringEquivalenceV3`](../../Midfall/LoweringV3/Statements.lean#L3927)
   as the QVM intermediate statement. Export the same observations
   from both quotient-mode proofs. The [prototype](../../Midfall/Compiler/CheckedGenerator.lean)
   combines its four conclusions for honest modeled executions. Prove
   totality on rejected inputs as well as accepted inputs, even when no
   successful Lean snapshot exists. Replace any open block axioms with
   lemmas on generated reachable states.

A **conditional** V3 result must state `SoundSide` for the return-to-Lean
direction and `CompleteSide` for the Lean-to-return direction, the
source initialization, codec and external-call hypotheses and entry
restrictions. Discharge the exceptional cases by proof or repair the
emitter while preserving the pinned reference. Never move a proof-dependent
restriction into `InputOK`.

## 6. Source constructors and public interface

1. Evaluate the parsed VK constructor. Its assembly must return exactly
   `R.plan.vk.runtimeBytes`, including the `0xfe` sentinel, header, points,
   offsets and the selected QVM program or Direct table. These bytes are
   **key data** consumed by the source. The [existing key execution theorem](../../Midfall/Compiler/Solidity.lean#L104)
   is a starting point for the complete constructor proof.
2. Give the source environment a VK object at the supplied address whose
   visible data is exactly that return. Interpret `code.length`, `codehash`
   and copies from the same bytes. Prove that the verifier constructor
   executes the precompile probes, checks the expected length and hash,
   and binds `AUTHORIZED_VK`. Prove rejection when a required probe or
   guard fails. Exact key data comes from the paired initializer. Never
   infer byte equality solely from a matching hash.
3. Derive the VK facts used by the Yul proof from that source context.
   If an intermediate theorem requires
   [`DeploymentV2`](../../Midfall/LoweringV2/Statements.lean#L1119),
   construct its modeled key facts here. No transaction or code deposit
   proof is involved.
4. Prove the outputs and dispatch rules for `AUTHORIZED_VK()` and
   `BUILD_ID()`, including permitted suffixes. Cover short inputs,
   unknown selectors and nonzero value. A successful getter cannot
   witness proof acceptance.
5. External QVM also needs the two-address verifier constructor,
   `AUTHORIZED_QUOTIENT()`, exact pin checks, evaluator initialization
   and the complete fallback call, as specified in
   [I4](IVC.md#i4-execute-the-external-evaluator).

## 7. Connecting the wrapper to Yul

Derive the entry facts used by the body proof by running the parsed
wrapper and its ABI guard. Account for memory initialization, free
pointer, reserved prefix, address cleanup, local bindings and rejection
before the main block. If the model uses a different memory layout,
prove agreement on all observable reads and noninterference on live
regions. Prove restoration or terminal exit where required.

For each mode connect the checked body AST to **executions** of the
generated operations. For QVM this includes the instruction stream
copied from the key, callbacks, stack and loop termination. For Direct
it includes the bound expressions, structured families, constants and
writes. Prove that failed paths cannot recover success. Close the
reference relation through the final pairing and exact ABI return.

## 8. External operations in the source model

Use explicit, total source-level specifications for calls and builtins.
The [Yul execution relation](../../Midfall/LoweringV2/Statements.lean#L1169)
has parameters for external calls and gas. Pin the abstract responses
and show the required calls are live. The source theorem assumes resources
suffice for the specified operations. It makes no claim about actual gas
budgets, forwarding, or resource exhaustion.

- Model Keccak, key data access, input and output lengths, memory copies,
  zero padding, returndata and failed-call effects. Prove the emitted code
  uses the correct addresses and encodings and handles status flags.
- Connect the modeled modexp, G1 addition, G1 MSM and pairing operations
  to the verifier. Track canonical fields, infinity, curve and subgroup
  requirements, G2 limb order, scalar handling and pairing results.
  Handle deliberate failing constructor probes. Record the precise
  [EIP-2537](https://eips.ethereum.org/EIPS/eip-2537) laws used.
- Prove the required mathematical laws or identify them explicitly in
  the trusted source model. Never assume a response just because it
  makes a proof succeed. For any wider nondeterministic failure model,
  prove no false acceptance separately. Full equivalence uses the
  specified functional behavior.

For a pinned evaluator prove the caller and callee together. State
[`EvaluatorTrust`](../../Midfall/LoweringV3/Widening.lean#L404) if the
environment supplies the account implementation. Size and hash are
external input data. Correct execution of the generated evaluator is a
proof obligation. No bytecode proof is part of M9.

### Production pairing boundary

Export separate results for the concrete [mathematical backend](../../Midfall/Compiler/Backend/Laws.lean)
and for a named external pairing operation `p`. A successful ceremony
receipt comparison binds files and a query. [`Receipt.ceremony`](../../Midfall/Compiler/Codegen/Receipt.lean)
also needs `Backend.product f = true` on that exact query. Preserve
this distinction in the certificate and the consumer's reported result.

- For the mathematical result derive representability and consistency
  from the typed setup and canonical encoding. For a supplied public
  point prove [`Denotes`](../../Midfall/Compiler/Ceremony/Format.lean)
  for the original bytes, including membership in the image of the
  pinned G2 encoding. Require a proof of that membership or record it
  explicitly as a remaining premise. No production secret is an input.
- For the external result bind `b.pairing = some f` to
  `frameOf j.input = some f`, the exact 768-byte two-pair frame. Apply
  [`Ceremony.oracle_iff`](../../Midfall/Compiler/Ceremony/Oracle.lean)
  with representability, `Pairing2 p` and the exact successful 32-byte
  response to derive attestation. Derive the backend laws and execute
  the verifier with that **same** `p`, including its final pairing.
  For M9 prove the shared setup relation for both keys.
- Record the proof or named trust assumption for the response, point
  representation, pairing law, other call and codec laws, and any
  evaluator account binding. Missing evidence blocks the corresponding
  claim. A conditional result must display every unresolved premise.
  Only discharged premises permit an unconditional result for the
  specified model. Setup provenance and secrecy remain separate.

## 9. Certificate contents and release gates

A machine-readable manifest should include these fields. Store the
canonical byte blobs alongside it. Digests index files for transport.

| Group | Mandatory data |
|---|---|
| Reference | Specification/profile version, git revision or exact source closure, Lean version, dependency pins including the vendored Yul changes, theorem names, hypotheses and kernel audit. |
| Input | Exact canonical VK, constraint system, SRS or checked commitment to every used component, field/domain, codecs, challenge and feature flags, configuration and provenance of the setup. |
| Generated | Mode, exact plan, layout, ordered wire slots and identity manifest, typed wrapper and body, [mode-specific evidence](QUOTIENTS.md), constants, VK payload, build ID, all required UTF-8 files and checker versions. |
| M9 | Both setup identities, equality of the KZG base and scaled G2 point, accumulator shape and order, batched reference, placement, evaluator file and pins when external, and explicit trust assumptions. |
| Parity | Both generator revisions, common canonical inputs, mode and placement, independent run records, four raw files for an inline comparison or six for external QVM, all role comparisons, comparator version and semantic transfer proof. |
| Source model | Solidity subset and version, Yul semantics, parsing and binding rules, constructor arguments and environment restrictions, external operation specifications and residual trust. |
| Audit | Frozen domain and budget versions, coverage and closed witness theorem names per row, exact theorem types and axiom closures, evidence consumed, recomputation results, pairing frame and evidence, residual assumptions and independent review. |

Release CI must fail when any of the following fail.

1. Clean build and exact recomputation in a pinned environment. Audit
   **each exported root**, including the concrete instance and evidence
   consumer for **each mode**. Allow only `propext`, `Classical.choice` and `Quot.sound`
   in kernel closures. No `sorryAx`, project axioms, native decision
   oracles or externally trusted solver results. Review theorem premises
   separately, since an axiom audit cannot detect a disguised assumption.
2. Independent parsing/inspection of the claim and artifact. The checker
   must reject a mismatch in the mode, VK, proof schedule, VM opcode,
   Direct site, coefficient, selector map, literal, binding, source
   bytes, VK payload, build ID or source model. Any file change must
   invalidate the original byte binding, including a whitespace change.
   Rechecking a new pair may establish parity under section 10.
3. Positive and negative witnesses for generation, native transport,
   source constructors, ABI dispatch and complete source execution.
   Exercise zero and exceptional challenges at the algorithm layer,
   empty and trailing data, reordered slots, noncanonical scalars,
   point encodings, wrong keys, failed probes and changed public inputs.
   Replays supplement the generic proofs.
4. Review trust in the Lean kernel, execution platform, pinned reference,
   Solidity subset, embedded Yul and external operation specifications.
   Name remaining assumptions. Require a source-only verification path
   that consumes no `solc` output. A downstream user of compiled
   contracts separately trusts compilation and the chain environment.
5. Require [Rust and Lean source parity](#10-rust-and-lean-source-parity)
   for every release artifact in each mode. Audit the parity checker and
   semantic transfer theorem. Run the paired generation and mutation
   tests in [P0–P4](EXECUTION.md#work-packages-and-dependencies).
   A missing run, refusal on an advertised input, skipped mode,
   missing file or difference beyond comments and formatting blocks release.
6. Require the [M9 gate](IVC.md#4-m9-release-gate), including the generic
   widened proof, both Rust-check corollaries, the F2 acceptance and
   rejection evidence, the evaluator and all paired source comparisons.
7. Require [compilation coverage](#required-compilation-coverage) and
   [closed witnesses](#kernel-checked-non-vacuity) for **each** required cell.
   Check the [production pairing boundary](#production-pairing-boundary)
   and the [independent audit](EXECUTION.md#independent-release-audit)
   on the same pinned revision. Fail on a missing cell, an unproved
   success assumption, a silent profile change or a stronger claim than
   the evidence supports.

## 10. Rust and Lean source parity

**Required result.** For every advertised input, run the repaired Rust
generator and the certified Lean 4 generator independently on the same
canonical input, mode and placement. Both must succeed. Compare QVM to
QVM and Direct to Direct. Match `Halo2Verifier.sol`,
`Halo2VerifyingKey.sol` and, for pinned QVM, `Halo2QuotientEvaluator.sol`,
including every embedded Yul block, modulo only comments and formatting.
QVM and Direct may differ
from each other as specified in the [cross-mode theorem](QUOTIENTS.md#6-release-theorem-and-tests).
Keep the advertised set independent of checker success. A mismatch cannot
be reclassified as an unsupported circuit to pass the gate.

**Inputs and provenance.** Use the merged Rust implementation on
`formal/baseline` with the [same repairs](PROGRESS.md#public-interface)
as Lean in both modes. Pin the repaired revisions, dependencies, templates,
feature string, deployment provenance tag, VK, constraint system, SRS,
public input layout, flags and mode. Derive `BUILD_ID` in both runs
from the same inputs. Save both raw output bundles and input manifests.
Do not copy one generator's output into the other, substitute a fixture,
or patch the files after generation. Record each run and exact bundle
separately in the section 9 manifest. Digests alone cannot establish parity.

**Equality relation.** For each file in its assigned role require both
of the following, with strict UTF-8 decoding and complete consumption.

1. Lex each original source in the pinned Solidity and Yul grammars.
   Compare the ordered sequence of token kinds and original spellings
   after discarding only whitespace and comments at valid boundaries.
   Preserve token separation, operators, pragma, identifiers, annotations,
   string contents, number spelling, declarations, order, addresses,
   opcodes, constants, VK data and `BUILD_ID`. Comment markers in strings
   remain literal data. Reject malformed input, unsupported syntax and
   unterminated comments. Compare before numeral conversion in
   [`Source.flush`](../../Midfall/Compiler/Source.lean#L48).
2. Parse each file in both bundles independently under section 5. Require the
   same syntax trees, scopes and bindings, including builtin resolution,
   before inlining or optimization. Ignore only source positions and
   comments and whitespace. No alpha-renaming, literal rewriting, statement
   reordering, algebraic simplification or equivalent but different
   quotient code is allowed. The internal printer lemma in section 5
   cannot relax this comparison.

For example, changing indentation or inserting a line comment between
statements preserves parity. Replacing `0x20` by `32`, renaming a helper
or swapping two independent writes fails parity even if behavior agrees.

**Generic proof.** Let `SameFiles` be the conjunction above for all roles
in the selected profile. Define `A.withFiles F` to keep the certified plan
and input while executing the supplied exact bundle `F`. Prove the following
once in Lean. The formulas below use the two base modes. Lift them to
the full target, including the exact Direct options, using `Codegen.generate`
and `Codegen.check`. Instantiate them for M9 with the widened API and
`SourceCorrectW`, including fallback execution and its return to the
caller. Projecting both Direct variants to `.direct` loses the option
binding required for parity.

```text
∀ L F, Parity.check L F = true ↔ SameFiles L F

∀ fuel I mode A F, Release.compile fuel I mode = some A →
  Parity.check A.files F = true →
    SameFiles A.files F ∧ SourceCorrect I mode (A.withFiles F)

∀ fuel I mode L F, Release.checkBoth fuel I mode L F = true ↔
  ∃ A, Release.compile fuel I mode = some A ∧ A.files = L ∧
       SameFiles L F ∧ SourceCorrect I mode A ∧
       SourceCorrect I mode (A.withFiles F)
```

Derive equality of constructor and call observations in both directions
from the parsed sources, including rejection and termination. Transfer the
section 4 theorem to the actual Rust files under the same assumptions.
The release consumer must check the common input and mode and both run
records. Define `Release.checkBoth` as the conjunction of
`Release.checkFiles fuel I mode L` and `Parity.check L F`. Require it for
every Rust bundle `F` and its independently produced Lean bundle `L`.
The reverse implication excludes a checker that always refuses on genuine
matching runs. Independent regeneration supplies Rust provenance.
Passing fixtures cannot prove that an unchecked Rust binary always emits
matching files. Report any separate universal Rust implementation theorem
and its assumptions explicitly.

Halo2 soundness, setup integrity and the consuming application's
interpretation of public inputs remain independent projects.
