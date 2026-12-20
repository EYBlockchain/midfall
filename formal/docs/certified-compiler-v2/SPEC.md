# Certified verifier compiler: specification

Status: **proposed**, revised 2026-12-13 after a design review. Companion to [PLAN.md](PLAN.md),
which records how each decision was made and orders the work. This document says what is proved,
about which objects, under which assumptions. Names in `code` that start with `Cert.` are
proposed; everything else already exists in the tree.

Supersedes the draft in [`../CERTIFIED-COMPILER.md`](../CERTIFIED-COMPILER.md) and
[`../certified-compiler/`](../certified-compiler/) wherever they disagree (see PLAN.md, "What
this replaces").

## 1. Two modes, one reference

| | **Clean mode** | **Compat mode** |
|---|---|---|
| Emits | Two Yul objects as `.yul` text: `Halo2VerifyingKey.yul`, `Halo2Verifier.yul` | The two `.sol` files today's generator emits with **embedded QVM** (no external evaluator), byte for byte |
| Generator | New proof-first compiler (`Midfall/Cert/`) | Existing Lean port of the Rust generator (`Midfall/Generator/`), unchanged |
| Guarantee | **Generic theorem**: for every supported input, exact equivalence with the reference. No side conditions. | **Validated compiler**: `compileCompat` = generate, then validate (fail closed). Generic soundness theorem; equivalence holds outside a fixed, named catalogue of exceptional events. No coverage guarantee. |
| Proof object | The exact `.yul` text, through a strict parser, under the vendored Yul semantics | The exact `.sol` text, through a strict template grammar, under a formal model of its Solidity shell plus the Yul semantics |
| Trusted after the text | `solc --strict-assembly --optimize` and the EVM | `solc --via-ir --optimize --optimize-runs 200` and the EVM |
| Quotient | Quotient VM (QVM): verified expression → QVM-bytecode compiler, interpreter proved once | Legacy embedded QVM; same interpreter proof, program checked per build |
| Deployment | Verifier contract + separate VK contract (EXTCODECOPY, code-hash binding, immutable) | Same scheme, legacy bytes |
| v1 witnesses | Poseidon (no accumulator), IVC decider (accumulator) | Same two inputs |

Both modes keep today's external interface: `verifyProof(bytes,uint256[]) returns (bool)`,
selector `0x1e8e1e13`, the repacked calldata layout of
[`decodeCalldata`](../../Midfall/Lowering/Calldata.lean), and the separate VK contract.

Neither mode makes any claim about bytecode. The theorem ends at the source text. solc, optimizer
included, is a named trusted component (decision G5).

**Out of scope for v1.**
- The deployed Sepolia "Moonlight wrap" contract. It came from an older generator, and its 8-word
  accumulator encoding is not supported by the current generator or the Lean reference.
- `RenderQuotient::ExternalPinned` (the three-contract build).
- A straight-line quotient evaluator contract. It comes later as a verified gas optimization.

## 2. The reference (left-hand side of every iff)

Fix an input `I` (section 3). Write `params I := ParamsVerifierKZG.ofParams I.srs.g2 I.srs.sG2`.

```text
-- no accumulator
Ref I π inst := verifyNative I.E Features.solidity (params I) I.vk inst π = .ok ()

-- accumulator (I.cfg.accumulator = some enc): Rust's two separate checks
Ref I π inst := verifyNative I.E Features.solidity (params I) I.vk inst π = .ok ()
              ∧ ∃ a, decodeAcc (toExec enc) I.E.g1 accTable (instWords inst) = some a
                   ∧ KzgAcc.check a (params I) accBases = true
```

- `verifyNative` is [`Halo2.verifyNative`](../../Midfall/Halo2/Exec/Native.lean) exactly as
  ported: compressed proof bytes, transcript exhaustion, every modelled `Fault` (including
  `.panic`) is rejection.
- The accumulator conjunct is the Lean form of what the Rust end-to-end test checks
  ([`RustAcceptsBoth`](../../Midfall/LoweringV3/Widening.lean)). It is **not** the legacy
  contract's α-batched check (`LeanAcceptsAcc`), which differs on `AlphaCollision`.
  `instWords inst` is the canonical big-endian word of each scalar.
- Degenerate challenges are part of the reference: x = 0, xⁿ = 1, x = ωⁱ, zero lookup
  denominators. Clean mode must match whatever `verifyNative` does there.
- Message-level form used internally:
  `RefMsgs I inst ms := verifyMsgs … inst ms = .ok () ∧ [accumulator conjunct]`.
- Calldata-level form:
  `RefCd I cd := ∃ ms instW inst, decodeCalldata L m I.E.g1 cd = some (ms, instW) ∧
  instOfWords? instW = some inst ∧ RefMsgs I inst ms`.

The generic theorems are stated over any `AdmissiblePairing` with the hypotheses of section 5.5.
The v1 release instantiates them with EthLib's concrete BLS12-381 and discharges those hypotheses
(section 8, decision G4). An uninstantiated generic theorem is never released on its own.

## 3. Inputs and the supported class

```text
structure Cert.Input where
  E        : VerifierEnv p G₁ G₂ Gₜ       -- as today
  vk       : VerifyingKey (Fr p) G₁
  srs      : ParamsKZG G₁ G₂               -- proof SRS (IVC decider: k = 20)
  accSrs?  : Option (ParamsKZG G₁ G₂)      -- accumulator SRS (IVC decider: k = 19)
  codecs   : VkPointCodecs G₁ G₂
  encG2    : G₂ → Bytes
  cfg      : GeneratorConfig               -- numInstances, numCommittedInstances, accumulator
  buildId  : String                        -- getter payload only; no semantic role
```

`Cert.Supported I` is a decidable predicate with a computable checker
`Cert.supportedB I = true ↔ Cert.Supported I`. It is stated **without reference to whether
compilation succeeds**. v1 class:

- KZG over the admissible pairing, `Features.solidity` exactly (truncated 16-byte challenges,
  committed instances, outer fewer point sets, single H commitment).
- One proof, one committed instance column, one public column of `cfg.numInstances` scalars.
  Single phase, no circuit challenges, no rotated instance queries.
- Accumulator: none, or the **point-and-scalar** kind with 7 × 56-bit limbs and **no fixed-base
  tail** (the existing [`AccShape`](../../Midfall/LoweringV3/Widening.lean) with
  `accKind = pointAndScalar`), as used by the IVC decider (offset 4, 12 words, 16 instances).
  If present, `accSrs?` agrees with `srs` on `g2` and `sG2`, as the one-`params` reference
  requires.
- Size bounds checked on the input: `k < 64`, every constraint-system count `< 2^32`, and
  `proofEnd + 32 + 32·numInstances < 2^36`.
- The emitted code must fit: runtime ≤ 24,576 B (EIP-170) for each contract. This is a
  **checked output bound**, so the compiler may reject an input in the class. That rejection is
  reported, not hidden. The coverage theorem (section 5.4) excludes it explicitly.

## 4. Clean mode: compiler structure

```text
compileClean : Cert.Input → Except Cert.Error Cert.Artifact
  Prog   := Cert.verifierProg I          -- stage A: the algorithm, written once
  IR     := Cert.lower Prog              -- stage B: IR passes, QVM packing
  Lay    := Cert.layout IR               -- stage C: memory/calldata/VK-data map
  Objs   := Cert.emit IR Lay             -- stage D: Yul objects (verifier + VK)
  Files  := Cert.print Objs              -- stage E: exact .yul text
```

### Stage A: the algorithm, written once

`Cert.Prog` is a **first-order** program: a list of instructions over numbered registers, built
by ordinary Lean code in a state monad that supplies fresh registers. Everything that depends only
on `I` (query lists, rotations, grouping by commitment slot, identity order, MSM shapes) is
computed by that Lean code *while building* the program. Only proof-dependent values live in
registers.

A first-order representation is deliberate. A higher-order one (HOAS/PHOAS) would need a
parametricity or well-formedness argument that Lean cannot obtain for free.

**What "written once" buys.** The concrete interpreter `Cert.eval` and the code generator run the
*same* `Cert.Prog`, so they cannot drift apart. It does **not** make `verifyMsgs` itself the
program: Theorem A below is a genuine equivalence proof between two Lean programs, and it is the
largest proof in the project. `verifierProg` mirrors the reference module by module so that each
step of Theorem A is local.

Operation signature (v1):

| Group | Operations |
|---|---|
| Proof stream | `readG1`, `readFr`, `assertEmpty` (with the reference's absorption, canonicality and validity rules) |
| Transcript | `absorbCommon`, `squeeze` (Keccak, 16-byte truncation) |
| Field | `const`, `add`, `sub`, `mul`, `neg`, `powStatic e`, `inv0` (0 ↦ 0), `invOrFail tag` |
| Data branch | `ifEq a b thenP elseP`, on runtime field values only |
| Group | `g1Const`, `g1Add`, `msm` (static length), `pairingCheck2` (one `DualMSM.check`) |
| Public input | `instWord i`, accumulator limb decode and point decode |
| Failure | `fail (f : Fault)` |

`Cert.eval : Prog → RtEnv → Except Fault Unit` is the concrete interpreter.

**Theorem A (algorithm = reference)**, generic:

```text
theorem Cert.verifierProg_correct (I) (hI : Supported I) (inst ms) :
  Cert.evalMsgs (Cert.verifierProg I) inst ms = .ok () ↔ RefMsgs I inst ms
```

**Runtime branches.** Every place where `verifyMsgs` branches or fails on a *runtime* value must
become an `ifEq`, an `invOrFail` or a `fail` in `verifierProg`. M2 starts with an audit that lists
them all. One is known:

- The KZG multi-open groups queries by point **value**
  ([`constructIntermediateSets`](../../Midfall/Halo2/Exec/Kzg/Utils.lean), the `findIdx?` on
  `q.point`). All points are `x·ωʳ` for static rotations `r`, and those are distinct unless x = 0.
- So `verifierProg` contains `ifEq x 0 (pcs with the collapsed partition) (pcs with the static
  partition)`. Both partitions are computed at compile time.

### Stage B: IR and passes

`Cert.IR` is SSA over the same signature, plus `qvmBlock (prog : QProgram)` for quotient
evaluation. Every pass `f` is proved semantics-preserving, failure included:
`Cert.evalIR (f P) = Cert.evalIR P`.

- **Quotient compiler.** `Cert.qcompile : QExpr → QProgram` (instruction stream plus constant
  pool), with `qrun (decode (encode (qcompile e))) = ⟦e⟧` for every valuation. It gives one
  fold per bucket: main and each selector, with global powers of `y` as in
  [`QuotientFold`](../../Midfall/Compiler/QuotientFold.lean).
- **Batch inversion** lowers a set of `inv0` to one modexp. The zero-skipping semantics must
  equal pointwise `inv0`.
- **Two pairing calls** in accumulator mode: one for the KZG pair, one for the accumulator pair.
  No α-batching.

### Stage C: layout

`Cert.Layout` maps SSA values to memory words, proof reads to calldata offsets (exactly
`ProofCalldataLayout`, so the calldata format is unchanged), and VK constants and the QVM program
to byte offsets of the VK contract's code. Live ranges are disjoint, and the region stays above
Yul's reserved prefix and below the bound in section 3. A relation `MemRel σ mem` links IR states
to Yul memory.

### Stage D: Yul objects

- **VK object.** The constructor returns the payload: a leading `0xfe`, then VK points, scalars
  and the QVM program. The `0xfe` (INVALID) makes the contract impossible to execute.
- **Verifier object.**
  - Constructor: takes the VK address, requires `extcodesize` and `extcodehash` to equal the
    length and Keccak hash of the compiled payload, then `setimmutable("vk", addr)`.
  - Runtime:
    1. Dispatcher: `verifyProof` plus the getters `AUTHORIZED_VK()` and `BUILD_ID()`; every other
       selector reverts.
    2. Reject nonzero `callvalue`.
    3. ABI shape guard: exactly the `decodeCalldata` conditions.
    4. Body: `extcodecopy` the VK, then one block per IR instruction.
    5. `return` of the ABI word 1.
  - The runtime contains no `SELFDESTRUCT`, `DELEGATECALL`, `CALLCODE`, `CREATE*`, `SSTORE`,
    `TSTORE` or `LOG*`. This is checked syntactically and used for persistence (section 5.1).
- Each IR instruction has one emission rule, proved once with the WP engine
  ([`wpSS_sound`](../../Midfall/Yul/Wp.lean), [`wpSS_exists`](../../Midfall/Yul/WpX.lean)):
  - from `MemRel σ m`, every run ends in `MemRel (step σ) m'`, or in a revert exactly when the
    IR fails;
  - an honest run exists.
- The QVM interpreter loop is proved once with [`LoopRule`](../../Midfall/Yul/LoopRule.lean):
  invariant = "the symbolic stack holds the fold of the decoded prefix"; measure = remaining
  program bytes. Compat mode reuses this proof.
- **Point validation is exact.** For every G1 point read from calldata, the emitted code rejects
  exactly the encodings the Lean decoder rejects: non-canonical coordinates, off-curve points,
  points outside the subgroup, and the reference's treatment of infinity.
  - EIP-2537 checks subgroup membership in MSM (0x0c) and pairing (0x0f), but **not** in G1ADD
    (0x0b).
  - So every proof point must reach a subgroup-checking precompile, or an explicit check, on
    every path where the reference would reject it. "Rejected later" is fine, as long as no path
    can return `true` first.
  - Proof obligation per read: `readG1` lowering ⇒ (Lean decode fails → the run cannot return
    `abiTrue`).
- **Literal gas, no `gas()`.** Every `staticcall` passes a literal gas amount. For each call site
  there is a proved inequality: that literal is at least the precompile's price for the site's
  fixed input length, **on every supported fork** (Prague and Osaka: EIP-2537 pricing for 0x0b,
  0x0c, 0x0f; EIP-2565 and EIP-7883 for 0x05).

### Stage E: text

`Cert.print : Objects → Files` and a strict tokenizer and parser
`Cert.parseObjects : Files → Option Objects`, reusing the total token parser of
[`YulParse`](../../Midfall/Lowering/YulParse.lean). Required facts:

- `parseObjects (print O) = some O`.
- The parser is deterministic and accepts only the emitted subset of Yul: no unknown builtins,
  no shadowing, numerals in one canonical form.
- Every theorem below is stated about `parseObjects (the exact file bytes)`, never about an AST
  that the compiler simply asserts.

## 5. Clean mode: theorems

Fix `I` with `Supported I`, and let `compileClean I = .ok A`, `parseObjects A.files = some O`.
`RunCall`, `Obs`, `abiTrue` and `returnView` are the vendored-semantics notions already used by
[`LoweringEquivalenceV3`](../../Midfall/LoweringV3/Statements.lean). The external-call oracle
is `callsOf product` (honest EIP-2537 + modexp) or its `permissive` weakening.

### 5.1 Deployment and persistence

`Linked O W aVK aV` means all of the following hold in world `W`:

- `code W aVK = payload`;
- `aV` runs `O.verifier.runtime` with `immutable "vk" = aVK`;
- `aVK` and `aV` are distinct legal non-precompile addresses.

Required theorems:

1. **Creation.** In any world with fresh legal addresses `aVK`, `aV`:
   - running `O.vk`'s creation code at `aVK` returns exactly the payload;
   - then running `O.verifier`'s creation code with argument `aVK` at `aV` succeeds;
   - the resulting world satisfies `Linked`.
2. **Constructor guard.** The verifier constructor succeeds **iff**
   `extcodesize(addr) = |payload|` and `extcodehash(addr) = keccak256(payload)`.
   - No claim is made that other addresses revert. An address with different code but the same
     hash would pass, and ruling that out needs collision resistance, which we do not assume.
   - Instead, every call theorem below is stated over worlds satisfying `Linked`, which pins the
     code bytes themselves.
3. **Persistence.** `Linked` is preserved by every call to `aV`: two outcomes plus the forbidden
   opcode list of stage D. The VK contract cannot execute.

   Other accounts' transactions cannot change code at `aVK` or `aV`. This holds because:
   - post-Cancun `SELFDESTRUCT` (EIP-6780) only deletes contracts created in the same
     transaction;
   - neither contract can run it anyway.

   This is stated as a modelling fact about the fork, not proved in the Yul semantics.

These replace the caller-supplied `DeploymentV2` and `EntryFrameV3` hypotheses. The entry frame
of each call is derived from the first statement of the runtime object.

### 5.2 Calls

For every world `W` with `Linked O W aVK aV`, every `cd` with the `verifyProof` selector, every
gas oracle `g`, and every run:

```text
(sound)    RunCall O W aV cd (permissive (callsOf product)) g obs → obs.isReturn →
             obs.returnData = abiTrue ∧ RefCd I cd
(outcomes) RunCall … → obs.view = returnView ∨ (obs.isRevertOrHalt ∧ obs.worldUnchanged)
(complete) RefCd I cd →
             (∃ obs, RunCall O W aV cd (callsOf product) sufficient obs) ∧
             ∀ obs, RunCall O W aV cd (callsOf product) sufficient obs → obs.view = returnView
(total)    a run exists under the honest oracle
```

- `sufficient` means the oracle grants every call its literal gas argument (see stage D).
- Gas for ordinary opcodes is not modelled at the Yul level; it is a bytecode property. It is
  measured and reported, not proved.
- The getters return their specified words, and the theorem covers them. A getter's success is
  never evidence of acceptance.

### 5.3 Transport and the end-user statement

With `encode I π inst` the existing repacker
([`calldataOfV3`](../../Midfall/LoweringV3/Statements.lean), re-exported under `Cert`):

```text
(transport) ∀ π inst, inst.size = m →
              (Ref I π inst ↔ ∃ cd, encode I π inst = .ok cd ∧ RefCd I cd)
(preimage)  ∀ cd, RefCd I cd → ∃ π inst, inst.size = m ∧ encode I π inst = .ok cd ∧ Ref I π inst
(headline)  ∀ W, Linked O W aVK aV → ∀ π inst, inst.size = m →
              (Ref I π inst ↔ ∃ cd, encode I π inst = .ok cd ∧ FundedYes O W aV cd)
```

`FundedYes` means: a sufficient run exists, and every sufficient run returns `abiTrue`.
`preimage` with `sound` gives: **any** returning call, including calldata not produced by our
encoder, is the encoding of a proof the reference accepts.

The left-to-right direction of `transport` needs `AcceptedWire`: every proof the reference
accepts decodes at the planned wire slots. It must be proved from the native read schedule,
not assumed. The checked reduction exists in
[`Transport.lean`](../../Midfall/Compiler/Transport.lean) (Codex draft, untracked).

### 5.4 Coverage

```text
theorem Cert.coverage (I) (hI : Supported I) (hFit : FitsEip170 I) : ∃ A, compileClean I = .ok A
```

`FitsEip170 I` is computed from `I` by the size model of the layout and emission stages, and is
proved to be equivalent to the output check. The release reports which inputs of the corpus fail
it.

### 5.5 Hypotheses of the generic theorems

The generic clean theorems may carry exactly these, each by name in the manifest:

1. `Eip2537.Holds I.E.g1 ⟨I.encG2⟩ product`: the precompiles implement the instance's group
   operations, codecs and failure cases.
2. `G1CodecLawsV3 I.E.g1`: compressed and uncompressed codec laws.
3. `KeccakFaithful`: the Yul `keccak256` builtin computes the same function as
   `Midfall.Common.Keccak.keccak256`.

**The v1 release discharges all three** for the EthLib instance (section 8). The released
theorems therefore have none of them.

Nothing proof-dependent, call-dependent or output-dependent may ever be a hypothesis: no
`SoundSide`, no `CompleteSide`, no `ValidV3`, no `PrepareLogSlots`, no entry frame.

## 6. Compat mode: certificate

```text
compileCompat I := do
  let files ← legacyRender I (flags := embeddedQvm)
  let Lc    ← Legacy.parseSol files
  let xs    ← Legacy.validate I (lower (verifierProg I)) Lc (legacyHints I)
  pure (files, xs)
```

`compileCompat` never releases unvalidated output. Its soundness theorem (Theorem C) is generic
over all inputs; there is no coverage theorem, so a validation failure means "no compat build"
for that input.

### 6.1 Byte identity

`legacyRender I` runs the existing port
([`Generator.Certified.generate`](../../Midfall/Generator/Certified.lean) then render) with the
**embedded-QVM** flag (decision G2).

- Byte identity with the Rust generator, run with the same flags at a pinned Rust revision, is
  established by golden tests on Poseidon and the IVC decider. This is testing, not proof, and
  the manifest says so.
- The existing IVC golden checks ([`IvcPartialKats`](../../Midfall/Generator/IvcPartialKats.lean))
  cover the **external**-evaluator render. A whole-file golden for the embedded-QVM accumulator
  render is an M0 deliverable.

### 6.2 Source semantics for the legacy `.sol`

- `Cert.Legacy.parseSol : Files → Option LegacyContract`: a strict grammar for the **fixed
  template family**: pragma, constants with literal right-hand sides, typed errors, immutables,
  constructor, getters, `verifyProof(bytes calldata, uint256[] calldata) external view returns
  (bool)` and its assembly blocks. Any text outside the family is rejected.
- `Cert.Legacy.shellSem`: our formal model of what solc does with that shell. It covers selector
  dispatch, the non-payable check, calldata ABI validation for `bytes` and `uint256[]`, constant
  substitution into assembly, the constructor and immutables, the getters, and how the assembly
  blocks are entered and left. It produces a Yul-semantics object.
- Fidelity of `shellSem` to solc is a **trusted modelling assumption**. It is mitigated by
  differential tests against solc's own `--ir` output and EVM execution, including malformed
  calldata.

### 6.3 Validator

The legacy contract and the clean IR do **not** compute the same intermediate values everywhere:

- the legacy lookup argument multiplies through by the denominators that the reference inverts;
- the legacy Lagrange code rejects roots of unity;
- the legacy PCS uses the static partition even at x = 0;
- the legacy final check batches two pairings with a Keccak-derived α.

A memory map alone cannot relate them. The validator therefore checks three kinds of evidence:

1. **Cuts** where legacy memory and clean IR values coincide. These come from the legacy plan's
   memory map: transcript outputs, challenges, evaluations, MSM inputs. Between cuts, the legacy
   assembly is symbolically executed and checked against `MemRel`.
2. **Divergence certificates** for each region where the two algorithms differ. Each certificate
   applies a lemma from a fixed library, proved once, and each lemma is tied to exactly one
   exclusion. Examples:
   - "product form = inverse form when no denominator is zero" (`lookupZero`);
   - "batched check = both checks unless α collides" (`alphaCollision`).
3. **The QVM.** The program is decoded and its denotation compared bucket by bucket with `⟦e⟧`.
   Comparison is structural, modulo the fold lemmas, not full ring normalization. The interpreter
   proof is shared with clean mode.

Exclusion catalogue (fixed; adding an entry requires a recorded decision):

| `Excl` | Event (on the decoded calldata and the reference trace) | Origin |
|---|---|---|
| `xZero` | challenge x = 0 (partition collapse) | static partition in legacy PCS |
| `xRoot` | xⁿ = 1 or x = ωⁱ in the rotation window | legacy Lagrange rejection |
| `lookupZero` | some f_j(x) + β = 0 where the reference panics | products instead of inverses |
| `alphaCollision` | `AlphaCollision` | α-batched final pairing |

The validator returns the exclusions it actually used. It fails closed on anything it cannot
check.

**Theorem C (validator soundness)**, proved once:

```text
compileCompat I = .ok (files, xs) →
  ∃ Lc, Legacy.parseSol files = some Lc ∧
  ∀ W, LinkedLegacy Lc W aVK aV → ∀ cd, (∀ e ∈ xs, ¬ e.holds I cd) →
    [sound, outcomes, complete, total of section 5.2 for Lc, with RefCd I cd]
```

Composed with transport, this gives the compat headline under `∀ e ∈ xs, ¬ e.holds`. The
certificate records `xs`.

## 7. Trusted computing base (v1 release)

| Item | Clean | Compat |
|---|---|---|
| Lean kernel (axioms `propext`, `Classical.choice`, `Quot.sound` only) | ✓ | ✓ |
| EthLib's EIP-2537, modexp and Keccak definitions match the Ethereum specification (tested by EthLib against reference vectors) | ✓ | ✓ |
| Vendored Yul semantics matches solc's interpretation of the emitted subset | ✓ | ✓ |
| Our Yul parser matches solc's on the emitted subset | ✓ | ✓ (assembly blocks) |
| `shellSem` models solc's Solidity shell | — | ✓ |
| solc, optimizer included (pinned version and flags), and the EVM fork | ✓ | ✓ |
| EIP-6780 code persistence (section 5.1) | ✓ | ✓ |
| Rust ↔ Lean port fidelity (`verifyNative` vs Rust; compat bytes vs Rust) | ✓ | ✓ |

All rows except the first are mitigated by differential testing, never by proof. Every release
runs one such check on solc: the optimized and unoptimized builds of each artifact must accept
and reject identically on the test corpus.

`native_decide` is not used in generic theorems. If a concrete witness uses it, the witness's
manifest lists `Lean.ofReduceBool`.

## 8. Concrete curve (v1, parallel track)

Instantiate `G₁, G₂, Gₜ` and the pairing with EthLib's BLS12-381
([`ethereum/EthLib`](https://github.com/ethereum/EthLib), Lean 4.36), which requires bumping
Midfall, the vendored Yul semantics, ArkLib and Mathlib to a co-resolving set. Then prove:

- `Eip2537.Holds`, from EthLib's `g1Msm_eq_ok_iff`, `bls12G1Add_eq_ok_iff`,
  `bls12Pairing_eq_one_iff` and `modexp_eq_ok_iff`, which include the EIP-2537 subgroup checks;
- `KeccakFaithful`, from `keccak256_eq`;
- `G1CodecLawsV3`, from EthLib's decoders, plus the compressed codec the reference uses;
- `AdmissiblePairing` and `PrimeOrderWith`, from EthLib's bilinearity and order lemmas.

EthLib has no rule for STATICCALL to a precompile. At the Yul level, the vendored `staticcall`
semantics supplies the call frame, so only the response function is taken from EthLib.

`Holds` was once proved unsatisfiable (R-63, since repaired). If any clause turns out
unprovable for the real curve, that is a **vacuity finding**: stop and repair the clause before
any further release work.

## 9. Release gates (per mode)

1. Clean build. Audited roots: no `sorryAx`, no project axioms. Theorem types reviewed for
   disguised hypotheses against section 5.5. The released theorems are the EthLib instances.
2. Kernel-checked instances, plus EVM runs, for **Poseidon** and the **IVC decider**:
   - compile (clean) or validate (compat);
   - deploy both contracts on a local EVM at each supported fork, using the emitted text compiled
     by the pinned solc with the pinned flags;
   - the honest proof returns `abiTrue`;
   - each of these reverts: a mutated proof, a changed public input, a trailing byte, empty
     calldata, a wrong selector, nonzero value, a non-subgroup point, and the wrong VK address at
     construction.
3. Differential:
   - clean and compat accept and reject identically on a randomized corpus outside the exclusion
     catalogue; inside it, compat diverges only where the catalogue says;
   - optimized and unoptimized solc builds agree.
4. Manifest:
   - input identity, mode, compiler and solc versions and flags, file digests;
   - the exclusions (compat);
   - the measured gas of the honest call (measured, not proved);
   - the trusted-base table of section 7.
