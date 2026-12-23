# Specification: proof architecture of the certified generator

Status: draft for review, 2026-12-21. Companion documents: [PLAN.md](PLAN.md) (phases),
[adr/](adr/) (decisions), [../GLOSSARY.md](../GLOSSARY.md) (vocabulary),
[contract-improvements.md](contract-improvements.md) (bug register).

This design is our own. `formal/baseline` validates one output at a time, its contract differs from
the Rust output, and its lowering proofs are unfinished, so its architecture is not carried over.
A few of its audited pieces are reused (§15) and its failures are treated as lessons (§16).

The Lean samples use the real names of the vendored Yul semantics and of the reused engine. They
are sketches: the prototype (§18) is where versions of them are first compiled.

## 1. Goals

1. A generator `gen` in Lean 4 whose output is byte-identical to `proofs/solidity-verifier` at the
   pin, with theorems that hold for every verifying key.
2. **Find bugs.** Every block lemma and every stage of the algebra theorem either closes or
   exposes a disagreement between the contract, the generator and the Rust verifier. Each one is
   logged in the bug register with evidence. A statement is never weakened silently to make a
   proof close (§13.3).
3. **Be readable.** A reader who knows Lean and PLONK, and has never seen this code, can open any
   file and learn what is claimed, why it is true and what it rests on. Documentation is part of
   the deliverable and has its own rules (§13.4).

## 2. Statements

### 2.1 Objects

```lean
/-- What the generator reads. Group elements are bytes here, because the generator prints them. -/
structure GenInput where
  vk     : VerifyingKey (Fr r) Bytes   -- the port's key type; commitments as EIP-2537 bytes
  srs    : RawSrs                      -- the G2 generator and s·G2, as EIP-2537 bytes
  config : GeneratorConfig             -- number of public inputs, accumulator encoding
  render : RenderOptions               -- key separate or embedded; quotient inline or external;
                                       -- diagnostics; layout `pin` or `raised` (§12.1)

structure Artifacts where
  verifierSol : String          -- with layout `pin`: compared byte for byte with the Rust output
  vkSol       : String
  code        : List ACode      -- the main block's code: what the theorems talk about (§5)
  headCode    : List ACode      -- the first block's code: the check of the two ABI head words
  ctx         : Ctx             -- the layout (with the read-only region, §7.1), the helper table
  headGuard   : Block EVM.Op    -- the first assembly block of `verifyProof`: `emitL headCode`
  main        : Block EVM.Op    -- the second: the guard of §12.1 if any, then `emitL code`
  payload     : List UInt8      -- runtime code of the verifying-key contract after its 0xfe byte

def gen (H : Hash) (I : GenInput) : Except GenError Artifacts

inductive Verdict | accept | reject   -- accept: the call returns the ABI word `true`
```

- The G1 generator is not an input. The Rust generator prints the curve's constant.
- `r` is the order of BLS12-381's scalar field. The generated text contains that modulus.
- `Decodes` (§2.6) ties these bytes to the abstract key and SRS points of the Reference:
  the key is the abstract key with every commitment encoded; the two G2 words encode the SRS
  points; the negation the generator prints is the encoding of the inverse point.

### 2.2 The contract's verdict

Defined through the shell model (§12) and the Yul semantics with precompiles and gas as functions.

```lean
structure Call where
  calldata : Bytes
  value    : U256
  size_lt  : calldata.size < 2 ^ 256   -- true of every EVM call; `calldatasize()` is a word

/-- `fmp`: the free-memory pointer solc compiled into the contract (decision 43). -/
def Contract.Accepts (A : Artifacts) (fmp : U256) (W : ExecEnv) (P : Precompiles) (H : Hash)
    (call : Call) : Prop :=
  ∃ V' st', Run (evmWithExternal (callsOf P) ExternalCreates.none ExternalGas.any)
      (Shell.code A fmp) (Shell.callState W H call) V' st' .halt
    ∧ st'.halted = some (.ret, abiTrue)

/-- A world in which any precompile call may fail, at any time, for any reason.
    A call either fails as the EVM makes it fail (flag 0, no return data) or answers as `P`. -/
def mayFail (P : Precompiles) : ExternalCalls where
  Call req st resp := resp = failedResponse st ∨ resp = responseOf (P req.target req.input) st

/-- Some run returns `true` when precompile calls may fail. -/
def Contract.AcceptsDespiteFailures (A : Artifacts) (fmp : U256) (W : ExecEnv) (P : Precompiles)
    (H : Hash) (call : Call) : Prop :=
  ∃ V' st', Run (evmWithExternal (mayFail P) ExternalCreates.none ExternalGas.any)
      (Shell.code A fmp) (Shell.callState W H call) V' st' .halt
    ∧ st'.halted = some (.ret, abiTrue)
```

**The free-memory pointer is a parameter** (2026-12-21; decision 43). The contract's first
instruction is `mstore(64, memoryguard(128))`, and solc replaces `memoryguard(128)` by a literal:
`0x80` plus the memory it reserves for the variables it moves off the stack. The generator does
not know that literal. The model used to fix it at `0x80`, which assumed the compiler hazard
F14 away. It is now `fmp`, any word, and every statement is for all of its values. Only the
`raised` layout reads the pointer (its guard); the statements that need it at or below the
layout's base there say so as a hypothesis (§2.4).

`W` is the chain state the call runs in: the accounts' code and the verifier's immutable. In
both definitions `gas()` may report any word, so neither verdict depends on a gas value.

The second definition uses the semantics as its authors wrote it: an external call is a relation
and may have several permitted answers, and `gas()` may report any word.

### 2.3 The Reference verifier's verdict

The contract reads 128-byte uncompressed points; the Rust verifier reads 48-byte compressed ones,
and a host-side program converts (`builder/repack.rs`).

**Restated 2026-12-21, for your veto (PLAN.md §3, decision 11).** The first version decoded the
calldata with a layout computed from the key. The version below has no layout in it: the verdict
is that the calldata is the conversion of a native proof which the Rust verifier accepts. It is
compiled, in `Midfall/Reference/Verdict.lean`.

```lean
/-- The Rust verifier on native proof bytes, hash as a parameter. At Keccak it is the port's
    `verifyNative`, by `rfl`. -/
def Reference.verify (E) (H : Hash) (F : Features) (params) (vk) (inst : Array (Fr p)) (π : Bytes) :
    Except Fault Unit

/-- The calldata the contract expects for a native proof and public inputs: selector and ABI
    head, each message the verifier reads from `π` in the contract's byte form, the inputs. -/
def Reference.repack (E) (H) (F) (vk) (inst) (π : Bytes) : Option Bytes

/-- Some native proof and public inputs are accepted by the Rust verifier, and the calldata is
    their conversion. -/
def Reference.AcceptsProof (E) (H) (F) (params) (vk) (cd : Bytes) : Prop :=
  ∃ π inst, Reference.verify E H F params vk inst π = .ok () ∧ Reference.repack E H F vk inst π = some cd

/-- The full verdict, for a contract generated for `ni` public inputs. -/
def Reference.Accepts (E) (H) (F) (params) (vk) (ni : Nat) (acc) (cd : Bytes) : Prop :=
  ∃ π inst, inst.size = ni
    ∧ Reference.verify E H F params vk inst π = .ok ()
    ∧ Reference.repack E H F vk inst π = some cd
    ∧ accumulatorOk E params vk acc inst   -- `True` when no accumulator is configured
```

In Lean this is `Midfall/Reference/Accepts.lean`. The features `F`, the count `ni` and the
accumulator encoding `acc` are arguments; the statement file passes the generator input's.
`accepts_iff` is its message form, for every hash.

**The count of public inputs was missing** (PLAN.md §3, decision 29; found by the second pass of
the port audit). The native verifier accepts any number of public inputs. The contract is
generated for one number and checks it (`eq(19, calldataload(NUM_INSTANCE_CPTR))` in the
deployed contract), and so does Rust's `encode_calldata` (`lowering/calldata.rs:121`). Without
the conjunct, a proof made for one public input satisfied the verdict of a contract generated
for two, which rejects it. With it, the last three conjuncts say exactly: Rust's
`encode_calldata`, configured for `ni` inputs, returns `cd` for a proof and inputs that the Rust
verifier accepts. It is in the Lean files (`Accepts`, `Carries`, the three events), with
`carries_count_eq`: the count is determined by the calldata.

| | First version | This version |
| --- | --- | --- |
| Speaks of | decoded messages (`verifyMsgs`) | the Rust entry point on native proof bytes |
| Calldata layout | part of the definition (`proofLayout vk cfg`) | absent; the messages are those the verifier itself reads |
| What a reviewer must trust | the layout computation and the decoder | the encoder of one message, which is two lines |
| Equivalent when | | the layout matches the verifier's reads, which the algebra theorem proves as a stage |

`acceptsProof_iff` (proved, for every hash) gives the message form that the algebra stages use:
`AcceptsProof` holds exactly when the calldata encodes a message list read from some native proof
and accepted by `verifyMsgs`. It needs one codec law, that decompressing a compressed point
returns the point (`G1CodecLaws.ofCompressed_toCompressed`, PLAN §3 decision 75). Nothing is assumed of the hash: no lemma of the port's transcript theory
depended on Keccak, and the general proof is shorter than the Keccak one it replaced.

**An obligation this version brings into the open.** The contract reads the calldata by the
generator's proof layout. The Rust verifier reads by its own schedule. The algebra theorem must
therefore prove that the two agree: the kinds and the number of the messages the verifier reads
depend only on the key and the features, and are the generator's layout. The port assumed this
as a hypothesis (`hsched` of `repack_spec_of_decodeRust`, whose docstring says "now proved") and
never proved it. With the first version of the verdict the same gap would have sat inside the
specification, unseen. It is a walk over the verifier of the same kind as the four the port
already has (`Pres`, `PresWidths`, `PresDecoded`, `PresSized`), and is planned in Phase 8.

Three facts from the port that the statement must fix (inventory §8, §11):

- **Features come from the input.** Challenge truncation is a compile-time switch of the Rust
  generator (`cfg!(feature = "truncated-challenges")`, `lowering/artifacts.rs:117`), so it is a
  field of `RenderOptions` here and `Features.of` reads it. The deployed Nightfall contract was
  built with truncation on. The port's `Features.solidity` hard-codes one setting and carries an
  open TODO.
- **A second switch.** The port's verifier also reads `E.dummyQueries`: whether the multi-open
  adds dummy queries, which Rust decides by the `fewer-point-sets` build feature together with
  a run-time switch (`proofs/src/poly/kzg/mod.rs:77-87`, `:331-334`). The statements fix it to
  `false`. The field's constants and `F::DELTA` are open in `E` too; the statements fix them to
  Rust's (`RustConstants`).
- **One shape.** `verify` handles one proof, one public-input column, and a committed instance
  equal to the identity. That is the supported class (§11).

**`accumulatorOk`** (decided 2026-12-21 from `accumulator-study.md`; PLAN.md §3, decision 14).
The Rust side never reads an accumulator out of public inputs: it encodes one and compares. So
the verdict is defined by reading the words as the generator's documentation and the circuit
define them, and then applying Rust's `Accumulator::check`. A round-trip lemma ties the reading
to the Rust encoder: reading what `as_public_input` wrote gives the accumulator back.

- **Coordinate.** Two words `a`, `b` denote `(a + 2^224·b + 1) mod p` when `a < 2^224`,
  `b < 2^168` and `a + 2^224·b ≤ p - 1`, and nothing otherwise (`p` the base-field modulus).
- **Point.** Four words denote the point with those two coordinates, when both are defined, the
  pair is not `(0, 0)`, and it is a point of G1.
- **Check.** `check(L, R)` is `e(L, [τ]₂) = e(R, [1]₂)` (`accumulator.rs:139-149`).

| Encoding | Words at the accumulator offset | `accumulatorOk` |
| --- | --- | --- |
| Point and scalar | for each side: 4 coordinate words, a flag, a scalar; then `T` tail scalars, `T` being 0 or 1 + the number of fixed and permutation commitments | both sides are defined, and `check(s_L·P_L, s_R·P_R + Σ t_j·B_j)`. A side is the identity when its flag is 1, whatever its coordinate words; the point of its words when the flag is 0; undefined otherwise. `B_j` are `-G`, the key's fixed commitments and its permutation commitments, in the order of their names as strings |
| Point pair | 4 coordinate words per side; no flag, no scalar, no tail | both points are defined, hence neither is the identity, and `check(P_L, P_R)` |

Three choices are made here:

- **Flag 1 means the identity whatever the coordinate words.** The circuit defines it so
  ("if `is_id` is set, the values of `x` and `y` are irrelevant and can be anything",
  `circuits/src/ecc/foreign/ecc_chip.rs:167-169`) and the contract does the same. Rust's
  encoder only ever writes one particular pair of words there. Reading by the encoder's image
  instead would make this a fourth exclusion; register B5.
- **The point-pair layout has no identity.** The contract rejects a side that decodes to
  `(0, 0)`, and so does Moonlight's native verifier (`proving.rs:152-164`). Plain
  `Accumulator::check` on two identities would accept; register A4.
- **Two separate checks, not one batched check.** The midfall tests and Moonlight's native
  verifier do two. `verify_final` does one, batched with a Poseidon-derived scalar that the
  contract does not use.

The port used to carry models of an older contract (`decodeAcc`, a point-pair layout of 10
words with flags, a batching scalar over the key digest, `batchedCheck`). Nothing in the verdict
used them and they were deleted on 2026-12-21; the verdict reads the accumulator with `readAcc`.

**In Lean** (2026-12-21): `Midfall/Reference/AccumulatorVerdict.lean`, 1,431 lines, compiled, no
`sorry`, standard axioms only.

| Theorem | Says |
| --- | --- |
| `accumulatorOk_pointAndScalar_iff`, `accumulatorOk_pointPair_iff` | the definition unfolds to the table above, so the table can be checked against a theorem |
| `accumulatorOk_asPublicInput_iff` | on what Rust's `as_public_input` writes for a collapsed accumulator, `accumulatorOk` is exactly Rust's `check` |
| `accumulatorOk_pointPairPublicInput_iff` | the same for the point-pair encoder (Moonlight's) |
| `readAccA_flag_one_congr` | with flag 1, the coordinate words do not matter |
| `readAccB_ne_one` | a point-pair reading never yields the identity |
| `decodeAccCoord_eq_accCoord` | the port's coordinate reader is the formula above |

Formalising it corrected five things:

- **`accumulatorOk` takes the verifying key**: the fixed bases of the tail come from it.
- **The port's fixed-base table is wrong at `-G`.** It stores the inverse of the identity, which
  is the identity, where Rust stores the negated generator (`circuits/src/verifier/mod.rs:119`).
  A tail scalar on `-G` then contributes nothing. The new file defines the table itself
  (`selfVkFixedBases`); the port's definition is to be corrected in Phase 2.
- **The check is stated as Rust computes it**, `e(L, [τ]₂) · e(R, n) = 1` with `n` the negated
  G2 generator held in the parameters. It is the equation above when the parameters hold that
  value, which is how they are read.
- **The limb shape is fixed** at 7 limbs of 56 bits. `Supported` must require it.
- **The round trip needs the collapsed shape** as a hypothesis: one base and one scalar per
  side, and the right side's fixed-base scalars for all names or none. Nothing in the Rust
  checks it; the producers collapse first. That the names are distinct and in Rust's order is
  stated, not yet proved.

#### Which Rust verifier this is

The port was compared with the Rust definition by definition (`port-audit.md`, first pass,
2026-12-21). It found the order of every read, absorb, squeeze and check to be Rust's. It also
made precise under which build and with which values the Lean function is the Rust one.

**Build and run conditions.**

| Condition | In Rust | In the reference |
| --- | --- | --- |
| Commit | `33281c58` | fixed |
| Transcript hash | Keccak (`keccak-transcript`) | the parameter `H` |
| Committed instances | on by default | `F.committedInstances`, required on |
| Truncated challenges | a cargo feature | `F.truncatedChallenges`; either value |
| Single quotient commitment | a cargo feature | required off in v1 |
| Trace | the cargo feature `solidity-verifier-trace`; with it, the verifier also panics when `x^n = 1` | not ported: the build without it, which is the production build |
| Dummy queries | added when `midnight-proofs` is compiled with `fewer-point-sets` **and** a run-time switch is on; the switch is on by default | one Boolean, required off in v1 |
| Integer overflow | wraps in a release build, panics in a debug or test build | wraps; both reject in every case compared |

- **Dummy queries need care** (audit finding F1). The port names its flag after a feature of the
  generator crate and says the production build never compiles the code in. That is wrong for a
  build with `in-circuit-fewer-point-sets`, which turns the proof system's feature on through
  the aggregation crate. In such a build the native verifier adds dummy queries unless the
  caller switches them off (`scoped_fewer_point_sets(false)`), as the IVC pipeline does. The
  generator decides the contract's layout by its own feature, not by that switch (register F13).
- The Lean function is right; its flag is renamed and documented in the new tree (PLAN.md §3,
  decision 22). The theorems are about the Rust verifier **run with dummy queries off**.
- The Nightfall build enables `truncated-challenges` and `keccak-transcript` only, so the code
  is not compiled in there.

**Values the reference takes as parameters.** The statements hold for every value. They are
about the Rust verifier when the parameters have Rust's values:

| Parameter | Rust's value | Where |
| --- | --- | --- |
| `vk.domain` (`omega`, its inverse, the barycentric weight), `csDegree`, the key digest | computed from the constraint system and `k` | `proofs/src/plonk/mod.rs:175`, `:233`, `:245-277` |
| `E.delta`, the field constants | `F::DELTA` and the field's constants | `plonk/permutation.rs:262` |
| `params` (three G2 points) | `g2`, `-g2`, `[τ]g2` of the SRS | `poly/kzg/params.rs:313-321` |
| The G1 codec | blst's compressed form, with its on-curve, subgroup and canonical checks | `curves/src/bls12_381/g1.rs:369-372` |
| The scalar decoder | accepts exactly the values below `r` | `fq.rs:739-741`; blst's `blst_scalar_fr_check`, portable C source read |

- A relation between these values enters a theorem only as a named hypothesis, where a proof
  needs it (§2.6). Equivalence does not need most of them: both sides use the same `omega`.
- The scalar decoder was the one open question of the audit (F6). blst's check returns true
  exactly for values below `r`, zero included, so the port agrees. Read in the portable C; the
  assembly variants were not read.

**Off the supported class, the port differs in one place** (F7): for a key with a challenge in
a phase that has no advice column, the port's `scatterIndexed` panics and Rust carries on. Rust's
key generation cannot build such a key. Corrected in Phase 2.

**The second pass** (`port-audit.md`, 2026-12-21) compared `repack`, the exclusions' definitions
and the rest of the constraint-system code:

- **`repack` plus the count check is Rust's `encode_calldata`** on every proof the verifier
  accepts, element by element: selector, head, points (same decompression; the identity is 128
  zero bytes), scalars, public inputs, and no calldata for a proof with missing or extra bytes.
  This holds when the verifier's reads are the generator's proof layout, which is the schedule
  obligation above.
- **The count was missing** from `Accepts` (above).
- **One encoder for two Rust functions.** The transcript absorbs a point with `to_input` and the
  repacker writes its coordinates itself. Both give 16 zero bytes and 48 big-endian bytes per
  coordinate, and 128 zero bytes for the identity (`transcript/implementors.rs`, `to_input`;
  `lowering/calldata.rs:73-85`). So one `toEip` for both is right. I read both functions.
- **The exclusions' definitions match the Rust and the template:** the split point, the single
  proof-dependent panic in `linearize` (`logup.rs:460`), the batching preimage and scalar
  (`FinalPairing.yul:16-28`).
- **Dead or stale port code**, not on the verdict path: an older repacker that rejects
  non-canonical scalars, an older batch frame with a key-digest slot, the contract-side
  accumulator models. Deleted in Phase 2.
- **Not reached by either pass:** the generator's own layout computation (it is ported in
  `Gen/Plan`, not part of the reference), and blst's C sources beyond the scalar check.

### 2.4 Theorems

In the tree each statement is a `Prop` about a generator, in `Midfall/Statements.lean`
(`Statements.Lowering gen`, and so on). Below, the binders are left out. In the tree the abstract
objects `G₁ … Gₜ E c₂ vk params product` are the fields of one `S : Setting`, and the six
hypotheses `hdummy` to `hcurve` are the fields of `S.Faithful I P` (`Midfall/Spec/Setting.lean`,
PLAN.md §3, decision 99). Unfolded, they are what is written here.

```lean
/-- What the generated code computes on a call, read as accept or reject. -/
def Meaning.Accepts (A : Artifacts) (fmp : U256) (W : ExecEnv) (P : Precompiles) (H : Hash)
    (call : Call) : Prop :=
  Shell.Selects call.calldata ∧        -- at least 4 bytes, and the selector of `verifyProof`
    ∃ w σ, Meaning.run A fmp W P H call = .returned w σ ∧ wordBytes w = abiTrue
-- `Meaning.run`: the meaning `semL` of `A.headCode`, then of `A.code`, from the state the shell
-- hands over: memory zero except the free pointer, which holds `fmp`; the variable `vk` bound
-- to the immutable.

/-- Exact. No assumption on the precompiles, the hash or `fmp`: any functions, any word. -/
theorem lowering (hgen : gen H I = .ok A) (hlink : Linked A W) :
    Contract.Accepts A fmp W P H call ↔ call.value = 0 ∧ Meaning.Accepts A fmp W P H call

/-- `Contract.Accepts` is "some run returns `true`". If one does, every run that ends does
    (PLAN.md §3, decision 112). -/
theorem every_run_agrees (hgen : gen H I = .ok A) (hlink : Linked A W)
    (hacc : Contract.Accepts A fmp W P H call)
    (hrun : Run (evmWithExternal (ordinaryCalls P) ExternalCreates.none ExternalGas.any)
      (Shell.code A fmp) (Shell.callState W H call) V' st' o) :
    o = .halt ∧ st'.halted = some (.ret, abiTrue)

/-- Where the cryptographic assumptions and the exclusions live. -/
theorem algebra (hgen : gen H I = .ok A) (hlink : Linked A W)
    (hdummy : E.dummyQueries = false) (hconst : RustConstants E)
    (hvk : Decodes E c₂ I vk params) (hcodec : G1CodecLaws E.g1)
    (hP : HonestPrecompiles P product) (hcurve : Eip2537.Holds E.g1 c₂ product)
    (hx : ¬ Excluded E H F params vk ni acc call.calldata)
    (hfmp : I.render.layout = .raised → fmp.toNat ≤ I.layoutBase) :   -- only `raised` reads `fmp`
    Meaning.Accepts A fmp W P H call ↔ Reference.Accepts E H F params vk ni acc call.calldata

theorem certified_generator … (the hypotheses of `algebra`) :
    Contract.Accepts A fmp W P H call ↔
      call.value = 0 ∧ Reference.Accepts E H F params vk ni acc call.calldata

theorem coverage (h : Supported I) : ∃ A, gen H I = .ok A

/-- Returning `true` never depends on a precompile call having failed. -/
theorem failure_monotone (hgen : gen H I = .ok A) (hlink : Linked A W) :
    Contract.AcceptsDespiteFailures A fmp W P H call → Contract.Accepts A fmp W P H call

/-- Proposed (decision 43): compiled with too much reserved memory, `raised` accepts nothing. -/
theorem guard_fails_closed (hgen : gen H I = .ok A) (hlink : Linked A W)
    (hraised : I.render.layout = .raised) (hfmp : I.layoutBase < fmp.toNat) :
    ¬ Contract.Accepts A fmp W P H call

/-- Proposed (PLAN.md §3, decision 34): the assembly does not touch memory below its base. -/
theorem memory_safe (hgen : gen H I = .ok A) :
    WindowUntouched (Linked A) 0x80 (layoutBase I) A.main
```

Three more statements were added on 2026-12-23. `Midfall/Statements.lean` has the exact text.

- **`SoundDespiteFailuresZeroSafe`** (PLAN §3, decision 157). `sound_despite_failures` without the
  exclusion A1. In place of the Rust verifier it has the zero-safe verifier: the Rust verifier with one line
  changed, which multiplies the other factors of a lookup's chunk where Rust divides and panics
  (`logup.rs:460`). A3 on that verifier's run is the only exclusion. It implies
  `sound_despite_failures`, for every generator.
- **`CertifiedGeneratorZeroSafe`.** The same in both directions, without A1; A2 and A3 on the zero-safe
  run are excluded.
- **`MemorySafeDespiteFailures`** (decision 158). `memory_safe` in the world where any precompile
  call may fail. Its second half says that the possible ends do not depend on the window. It does
  not say that the same calls fail.

`verifyProof` is not payable, so a call that carries value is rejected; `call.value = 0` says so
(decision 30). `memory_safe` is explained in §12.1.

**`hfmp` is the compiler hazard F14 as a hypothesis, for the layout that can state it**
(decision 43).
- For `raised`, the base is `0x1000` and the meaning needs the bound: the guard, the first
  statement of the main block, rejects every call otherwise. That is `guard_fails_closed`, so
  `sound_despite_failures` needs no bound.
- For `pin`, nothing is assumed. The pinned code does not read the pointer, so the statements
  hold of the Yul for every `fmp`. What is not covered is the compiler: solc promises to
  compile a `memory-safe` block as its Yul only if the block leaves `[0x80, fmp)` alone, and
  the pinned layout starts at `0x80`. So for a pinned contract compiled with reserved memory,
  such as the deployed Nightfall verifier (`fmp = 0x8e0`), the step from the Yul to the
  bytecode rests on `formal/tools/spillcheck`, a test per compiled contract and key (§12.1).
- The old statements are the case `fmp = 0x80`; the new ones imply them.

**Two corrections that writing the statements in Lean forced** (2026-12-21; decisions 35, 36):

- **The meaning includes the selector and the first assembly block.** The main block reads
  neither the selector nor the two ABI head words; the dispatcher and the first block do. With
  the meaning of the main block alone, `lowering` and `algebra` were each false: change the
  selector of an accepted calldata, and the contract and the Reference both reject while the
  main block's meaning accepts. Their composition was true. Now each part is.
- **`algebra` has five hypotheses the earlier text did not write.**
  - `Linked`: the meaning reads the size and the hash of the key contract's code from the chain
    state. Without `Linked` it may reject calls that Rust accepts. (The key's bytes come from the
    layout.)
  - `G1CodecLaws E.g1`: the codec is a parameter, and its laws are needed. Among them, since
    2026-12-22, that every point survives the 48-byte form (decision 75): without it the statement
    is false for a codec that loses a point (`Proofs/Algebra/Schedule/Codec.lean`).
  - `HonestPrecompiles P product`: `P` is a bare function, so "the precompiles of the EIP-2537
    hypothesis" has to be said: `P` is the byte-level model with the pairing oracle `product`.
    Since 2026-12-23 this is asked only on the inputs that the contract can send (§2.6).
  - Dummy queries off (decision 22).
  - `RustConstants E` (PLAN §3 decision 68, 2026-12-22): Rust's `F::DELTA` and field constants.
    Without it `algebra` is false for another `DELTA`.

Two compositions are proved in the statement file, for any generator: `lowering` and `algebra`
give `certified_generator`; `failure_monotone`, `certified_generator` and `guard_fails_closed`
give `sound_despite_failures`.

In every statement `F`, `ni` and `acc` are not free: they are the features, the number of public
inputs and the accumulator encoding of the generator input `I`. The statement file writes them
as `Features.of I.render`, `I.numInstances` and `I.accumulator`. The scalar field is BLS12-381's
(`p := r`), because the generated text contains that modulus.

How to read each one:

- **`lowering`.** Take any input on which the generator succeeds and any chain state in which the
  two generated contracts are deployed and linked. Then a call returns `true` exactly when the
  program's meaning, a function on 256-bit words, says accept.
  - It holds for every behaviour of the precompiles and of the hash.
  - It says nothing about whether accepting is right. That is the next theorem.
  - "Does not return `true`" covers every other ending: revert, invalid opcode, returning
    anything else.
- **`algebra`.** Suppose the precompiles implement the curve and the pairing, and the bytes in the
  input encode the abstract verifying key. Then the meaning says accept exactly when the Rust
  verifier accepts the proof that the calldata encodes, unless the call is excluded.
  - It never mentions Yul, memory addresses or gas.
  - The exclusions are the three events of §2.5 and nothing else.
- **`certified_generator`.** The two above, composed. This is the sentence a user of the contract
  relies on.
- **`every_run_agrees`.** The model of the EVM lets `gas()` report any word, so a call has many
  runs, and `Contract.Accepts` says that one of them returns `true`. This theorem says that then
  every run that ends returns `true`, so the chain's run is one of them. It speaks of the world in
  which no precompile call fails; with failing calls the claim is false (a call that can return
  `true` can also run out of gas), and `sound_despite_failures` is what holds there. Proved by a
  second walk of the shell, with "every run" for "some run"
  (`Midfall/Proofs/Lowering/Shell/AllRuns.lean`).
- **`coverage`.** The generator does not fail on a supported input.
  - Without it the other theorems could be empty: a generator that always fails satisfies them.
  - `Supported` is a condition on the input alone, so it can be checked before generating.

**Gas.** The Yul semantics does not meter gas, and a precompile is a function of its input. On
chain a call can also run out of gas, in the contract or inside a precompile call.

- Running out in the contract itself reverts the call, which is a rejection.
- Running out inside a precompile call makes that one call fail and the contract continues. This
  is the case a proof must cover, because a call site that ignored the failure flag would go on
  with stale memory.

`failure_monotone` covers that case (added 2026-12-21 at your request).

- **`failure_monotone`.** Take a world in which every precompile call may fail, independently,
  and `gas()` may report anything. If some run in that world returns `true`, then the call
  returns `true` in the world where no precompile call fails.
  - So a failed call can turn acceptance into rejection and never the reverse.
  - It is stated on the contract, not on the meaning, so it reads without knowing the IR.
  - Why a relation and not a function: gas can make the same call succeed once and fail later.
    A precompile modelled as a function of its input cannot say that. A relation can.
  - It makes no cryptographic assumption.

With it, and with `certified_generator`, the on-chain reading is:

- **Returns `true` implies the Rust verifier accepts**, whatever the gas. In Lean:

  ```lean
  theorem sound_despite_failures …
      (h1 : ¬ LookupZeroDenominator E H F vk ni call.calldata)              -- A1
      (h3 : ¬ AccPairingCancels E H F params vk ni acc call.calldata) :     -- A3
      Contract.AcceptsDespiteFailures A fmp W P H call →      -- for every `fmp`
        Reference.Accepts E H F params vk ni acc call.calldata
  ```
  A2 is not excluded: it is the event that the Rust verifier accepts (§2.5). The first form excluded
  all three (PLAN.md §3, decision 99).
- **The Rust verifier accepts implies returns `true`**, for a call given enough gas. How much is
  enough is not proved.

Splitting here is the main structural decision. The lowering theorem is about code and holds for
any precompile behaviour, so no curve fact can leak into a code proof. The algebra theorem is
about functions on words and never mentions Yul.

### 2.5 Exclusions

```lean
/-- Events on which the contract and the Rust verifier are known to give different verdicts. -/
def Excluded (E) (H) (F) (params) (vk) (acc) (cd : Bytes) : Prop :=
  LookupZeroDenominator … cd ∨ EvalChallengeInDomain … cd ∨ AccPairingCancels … cd
```

Each event is stated the way `Reference.Accepts` is: there is a native proof that the Rust
verifier reads, the calldata is the conversion of what it read, and the Rust run on it has a
stated property. Nothing mentions the contract's code or a calldata layout.

| | Event, in words | Rust verifier | Contract | Verdicts differ how |
| --- | --- | --- | --- | --- |
| A1 | Rust reads the proof up to the evaluations and then panics inverting a lookup denominator that is zero. The calldata carries the messages it read, then anything | rejects (`logup.rs:460`) | multiplies without inverting, and goes on to some verdict | the contract may accept where Rust rejects |
| A2 | Rust **accepts** a proof whose evaluation challenge `x` has `x^n = 1` | accepts | reverts (`Lagrange.yul:89`) | the contract rejects where Rust accepts |
| A3 | An accumulator is configured, both separate pairing equations fail, and the contract's combined equation holds for its scalar `α` | rejects | passes its one pairing check | the contract may accept where Rust rejects |

In Lean: `Midfall/Spec/Exclusions.lean`, 1,246 lines, compiled, no `sorry`, standard axioms only.
The event A2 is named `EvalChallengeInDomain` there.

**Why on native bytes.** My first version quantified over any message list whose contract
encoding is the calldata. The encoding is not injective across message lists of different
shapes: the first word of a point is below `2^128`, so one point and four scalars can share
bytes. A call that both sides accept could then have been excluded through a second,
differently shaped reading of its bytes. With the event stated on what the Rust verifier itself
reads, the shape is the verifier's, as in `Accepts`. Found while formalising, by the task that
wrote the definitions.

**A2 is narrower than first written** (PLAN.md §3, decision 20). It was "the challenge lies in
the domain". When Rust rejects such a proof the contract's revert agrees, so only the case where
Rust accepts needs excluding. The theorem is stronger for it, and the event no longer needs the
challenge of a failed run.

**A1 is the one event on a failing run.** Rust panics before it has read the opening messages,
so the calldata's tail is unconstrained in the event. The event does not depend on that tail.

**A1 names no line of Rust's source** (PLAN.md §3, decision 114). It says "the linearization
panics". Until 2026-12-22 it said "panics at `logup.rs:460`", the name the port gives that panic,
so its meaning hung on a string. For a generated contract, a proof with all the messages of its
key, and `x` outside the domain, Lean proves what the panic is: some input `f` of some lookup of
the key has `f(x) + β = 0`, computed from the proof's evaluations (`linearize_panics_iff_gen`,
`Midfall/Proofs/Algebra/Main.lean`).

**Facts proved about the events:**

- With no accumulator configured, A3 cannot happen.
- If exactly one of the two separate equations holds, the combined one fails; so A3 means both
  fail. If both hold, the combined one holds. This needs `α ≠ 0`, which the contract ensures by
  replacing 0 with 1, and that the target group is a module over a prime field.
- A2 implies that Rust accepts (`accepts_of_evalChallengeInDomain`), with no hypothesis.
- A1 and A3 imply that Rust does not accept (`not_accepts_of_A1`, `not_accepts_of_A3`), from three
  facts on what the port reads, stated as named definitions and proved in
  `Midfall/Proofs/Algebra/Schedule/`:
  - `ReadKindsDetermined`: two successful reads with the same public inputs have the same
    sequence of message kinds. Needed for A3.
  - `ReadKindsPrefix`: the kinds read before the panic are a prefix of those of any successful
    read. Needed for A1.
  - `PrefixRunDetermined`: the run up to the evaluations depends only on the bytes it consumes.
    Needed for A1.
- The public inputs are determined by the calldata (`carries_inst_eq`), with no layout.
- The contract's revert condition in the Lagrange block is exactly `x^n = 1`, whichever
  rotations it inverts.

**Two obligations for the algebra proof**, stated in the definitions' docstrings:

- `α` is a hash of bytes. So the four points the contract hashes must be exactly the Rust run's
  two pairing inputs and the accumulator's two sides, not equal up to a sign or a scalar.
- The hash in `α` is the parameter `H`, so `H` must be what the Yul `keccak256` computes. That
  is how the hash enters the Yul semantics already (ADR 0004).

#### The two directions

Because each event has a direction, the algebra theorem is proved in a sharper form, and the
approved `certified_generator` follows from it (PLAN.md §3, decision 21):

```lean
/-- If the contract accepts, the Rust verifier accepts, unless A1 or A3. -/
theorem sound … : Contract.Accepts A W P H call →
    Reference.Accepts … call.calldata ∨ LookupZeroDenominator … ∨ AccPairingCancels …

/-- If the Rust verifier accepts, the contract accepts, unless A2. -/
theorem complete … : Reference.Accepts … call.calldata →
    Contract.Accepts A W P H call ∨ EvalChallengeInDomain …
```

So a challenge in the domain can never make the contract accept a proof Rust rejects, and
`sound_despite_failures` excludes A1 and A3 only.

**Without A1** (2026-12-23, PLAN.md §3, decision 157). Against the zero-safe verifier of §2.4 there
is no event A1, because that verifier does not divide. If the contract accepts, the zero-safe verifier
accepts, unless A3 occurs on its run. What Rust accepts it accepts too (`zeroSafe_accepts_of_accepts`),
and what it accepts Rust accepts or A1 has happened (`accepts_or_a1_of_zeroSafe`,
`Midfall/Proofs/ZeroSafe/Bridges.lean`). That it is sound as a proof system is not proved.

#### Why a prover cannot use the events

The argument has two steps (PLAN.md §3, decision 113).

1. **Counts, proved** in `Midfall/Proofs/Rarity.lean`. Fix what the transcript holds before a
   challenge is drawn. Then at most `n` values of `x` give A2 (`a2_count`); for four fixed points
   with Rust's two equations not both true, at most one `α` gives A3 (`a3_atMostOne`); for fixed
   polynomials `f₁ … fₘ`, at most `m` values of `β` make some `fⱼ + β` zero, and for any other `β`
   at most `deg f₁ + … + deg fₘ` values of `x` make a denominator zero (`a1_beta_count`,
   `a1_x_count`).
2. **Odds, not proved.** With Keccak as a random function, a challenge hits a set of `k` values with
   odds `k / r` on each try. So: A2 about `2^21 / r ≈ 2^-234` for Nightfall; A3 at most `2 / r`
   (the contract turns a draw of 0 into 1); A1 below `d · 2^21 / r` per input of degree `d`.

**A1 itself is not rare.** The counts for A1 assume that the `fⱼ` are polynomials fixed before `β`
and `x`, which holds when the proof's evaluations are the values of the committed polynomials. The
prover sends the evaluations after `x`, so with a wrong evaluation, say `-β` for an input that is one
advice column, they reach A1 at will. What is rare is A1 **with the contract accepting**: that needs
the multi-open check to pass on a wrong evaluation, which the binding of KZG commitments excludes, a
cryptographic assumption that is not proved here. Earlier text said that no prover can steer a proof
into A1; that was wrong. Found by writing the counts in Lean: the statement of `a1_x_count` needs
polynomials, and the evaluations in a proof are not polynomials.

### 2.6 Named assumptions

| Name | Used by | Content |
| --- | --- | --- |
| `Eip2537.Holds` | algebra | The precompile function agrees with the abstract group and pairing on valid encodings, and rejects invalid ones. Exists in `Assumptions/Eip2537.lean`. |
| `Decodes` | algebra | The bytes in the input encode the abstract key and SRS points. |
| `G1CodecLaws` | algebra | The point codec is a parameter. Its laws: decoding an encoding gives the point back, in the 128-byte and in the 48-byte form; an accepted string is the encoding of its point; the identity is 128 zero bytes; an encoding has the EIP-2537 frame shape. |
| `HonestPrecompiles` | algebra | On every input that the contract can send (`SentByContract`), the precompile function is the byte-level model of G1ADD, G1MSM, the pairing check and MODEXP, with the pairing product as an oracle. The condition is about the shape only: 256 bytes for G1ADD, a positive multiple of 160 for G1MSM, 768 for the pairing, and for MODEXP 192 bytes that begin with the lengths 32, 32, 32. Nothing is said of other inputs or of other addresses (PLAN §3, decision 155). |
| Dummy queries off | algebra | The Reference's runtime switch is `false` (decision 22). |
| `RustConstants` | algebra | The Reference runs with Rust's field constants and `F::DELTA` (decision 68). |
| Domain | none: checked by `gen` | The key's `omega` has order `n = 2^k` in the scalar field. It is decidable from the input, so `gen` checks it and refuses otherwise (decision 37). The ZKsync proof took the matching step as an axiom. |
| `Linked` | lowering | The verifier's immutable names an address whose code is `0xfe ‖ payload`, and that address is not 1 (§12). The code hash is not assumed: it is computed with `H`. |
| Keccak link | deployment | The Keccak the generator was run with is the EVM's. Not a hypothesis of the theorems, which hold for every `H`. |
| Shell model | lowering | The Solidity outside `assembly` behaves as §12 says, and solc compiles the assembly as its Yul. The second part needs the memory-safe promise: kept by the `raised` layout, tested per artifact for `pin` (§12.1, register F14). |
| Port fidelity | meaning of the result | `verifyMsgs` is the Rust verifier. |

**These assumptions do not contradict each other.** `Midfall.Witness.exists_faithful` gives, for every
input with `Witness.RealPoints`, groups, a pairing, codecs, a key and precompiles for which the first
six rows of the table hold. `RealPoints` asks that the commitments and `g2` be points that the
precompiles accept (on the curve and of order `r`), that `g2` not be infinity, and that `sG2` be a
multiple of `g2`; the last cannot be computed from the input. `hypotheses_hold` adds the other hypotheses of the main theorem. The points
are those of BLS12-381; the pairing is defined from discrete logarithms and is not the ate pairing.
The precompile function there is the byte model itself, so the theorem is no evidence that a real chain's
precompiles are honest, and it could not show the place where the model differed from an EIP (register, H12;
corrected on 2026-12-23). It exhibits no accepted call.
That the real chain satisfies the assumptions is not proved, and cannot be here (PLAN §3, decision
101).

## 3. Layers

```
 .sol text  ──parse/print round trip──  syntax tree with trivia
                                              │ erase trivia
 Solidity shell model  ───────────────  Yul AST   (vendored powdr semantics, precompiles as a function)
                                              │ is the erasure of
                              annotated code, built by the generator from plan records
                                              │ LOWERING: the check accepted it; the check is proved
                                              │ sound once, one case per construct
                              word-level meaning: Store → next Store | reject
                                              │ ALGEBRA 1: words are field and group values (EIP-2537 hypothesis)
                              typed program: the contract's algorithm on field and group values
                                              │ ALGEBRA 2: same verdict as the Rust verifier (exclusions)
                              Reference verifier on decoded messages
```

| Layer | Objects | Proved how |
| --- | --- | --- |
| Text | `Cst`, printer, parser | One printer; round trip, once (planned; today the print is compared with the deployed text) |
| Code | `Stmt EVM.Op`, runs of the Yul semantics; the annotated code `ACode` and its check | Soundness of the check, by cases on the construct, once (§5.6) |
| Slots | `Layout`, `Store`, the invariant `Inv` | Byte-level lemmas, once; then only named slots |
| Words | the meaning `semL` of the code, read as `Meaning.Accepts` | Defined once, by recursion on the code; one meaning lemma per builder says what it computes |
| Typed | the typed program (§10) | Written once; equal to the words by rewriting, on the good path |
| Field | `ZMod r`, `G₁`, pairing | Ordinary algebra, no memory, no Yul |

### 3.1 How the headline theorem is assembled

Each step names the piece that provides it. To be confirmed by the prototype (§18).

1. **Unfold the generator.** `gen H I = .ok A` gives three facts: `A.code` is the plan's code; the
   check `checkL` accepted it from the entry state; the emitted text is the print of the shell
   wrapped around `emitL A.code`, after the guard of §12.1 if the layout has one (§9).
2. **One contract for the whole assembly body.** `holds_ordinary` (§5.6) turns the check's
   acceptance into a single fact: started from a state that represents a store, every run of the
   body ends as the meaning `semL` says, and such a run exists.
3. **The entry state.** The shell model (§12) and `Linked` describe the state in which the body
   starts: calldata as passed, the immutable address, the code at that address. The dispatcher
   reaches the body exactly for the right selector with no value and a well-formed ABI encoding,
   and reverts otherwise.
4. **Both directions from one judgement.**
   - If a run returns `true`, the meaning is accept. Otherwise the all-runs half of `Triple` puts
     every run in a rejecting state.
   - If the meaning is accept, the existence half gives a run that returns `true`.
5. **From words to the Rust verifier.** The meaning is a composition of stage functions, and so is
   `verifyMsgs`. The algebra theorem is one lemma per stage (§10), each saying that on the good
   path the typed view of the contract's stage output is the Reference's intermediate value, plus
   one lemma saying that leaving the good path ends in rejection on both sides.
6. **Compose.** The headline theorem is steps 4 and 5 joined by transitivity of `↔`.

### 3.2 What is proved per piece of code

Nothing about Yul. The lowering of every family follows from the one soundness theorem (§5.6),
because the check runs inside `gen`. Per family builder there are two proofs, neither of which
mentions Yul or the EVM state:

| Proof | Statement | Technique | For |
| --- | --- | --- | --- |
| Acceptance | from any state that knows at least `S`, the check accepts the family's code and leaves at least `T` | triples and the loop rule (§5.8) | `coverage` |
| Meaning | `sem` of the family's code is this closed form on the store | the two `forIter` rules and one lemma per helper (§5.9) | `algebra` |

There is no exception. Since milestone M2 the quotient interpreter is checked code as well
(§7.1), and no proof outside the soundness of the check steps through Yul.

### 3.3 How `failure_monotone` is proved

1. **Sites.** Every precompile call in the IR has a static site: its construct, and the loop
   index when it sits in a loop. The meaning takes its answers by site (§5.3), so "this call
   failed and that one did not" is expressible even for two calls with the same input.
2. **One extra rule, for runs where calls may fail.** For every run under `mayFail P`, there is a
   choice of answers by site, each either a failure or `P`'s answer, such that the run ends as
   the meaning says for that choice. It is an all-runs statement only; no run needs to exist.
   - Code that makes no external call runs the same in every world. That is one lemma on the
     syntax, so every such construct gets the rule for free from its ordinary contract.
   - Only the call-site construct and the helpers that contain a call (`scalar_inv`, `batch_invert`,
     `ec_pairing`) are proved again, in the weaker all-runs form.
   - Sequencing and loops combine the choices, because a block's meaning looks only at its own
     sites.
3. **On the meaning.** If any reached site is answered with a failure, the verdict is reject.
   This is where a call site that ignored its flag would be found.
4. **Compose.** An accepting run under `mayFail P` gives an accepting choice of answers (2), which
   therefore has no failure at a reached site (3), so it is `P`'s own answers, and the lowering
   theorem turns that into acceptance under `P`.

All four steps are now proved for any checked program (§18.4). Round 2 had steps 1, 2 and 4,
and step 3 as two proof obligations per block.

**Step 3 as a check, not a proof per program** (design of 2026-12-21, to be tested in the
prototype's merge round). The contract handles a failed call in one of two ways: it reverts at
once, or it clears a flag variable and tests the flag later. Both are visible in the syntax, so
step 3 can be a static check inside `gen`, proved sound once, like the address check.

- The meaning also returns one bit, *diverged*: some call so far was answered with a failure
  where `P` would have answered. Under `P`'s own answers the bit is always false.
- The check carries two facts through the code. *Clean*: no call can have diverged here. And a
  set of *flag variables*: variables that are zero if a call has diverged.

| Code | Effect on the check |
| --- | --- |
| `x := staticcall(…)` reached while clean | not clean after; `x` is a flag |
| `x := staticcall(…)` reached while not clean | rejected by the check: an earlier failure could be overwritten |
| `if iszero(staticcall(…)) { revert(0, 0) }` | unchanged: a failure rejects at once |
| `x := and(a, b)` with `a` or `b` a flag | `x` is a flag |
| `x := e`, `e` not known to be zero after a divergence | `x` is no longer a flag |
| `if x { … }` with `x` a flag | clean inside the body; the two paths are joined after it |
| `if iszero(x) { revert(0, 0) }` with `x` a flag | clean after |
| helper call | the helper's body is followed with the flags of its arguments |
| the closing `return` | must be reached clean |

- **Lemma A** (generic, by induction on the code): if the diverged bit is false at the end, the
  meaning equals the meaning under `P`'s own answers.
- **Lemma B** (soundness of the check, by the same induction): if the check passes, the
  invariant "clean implies not diverged, and diverged implies every flag variable is zero" holds
  throughout, so an accepting end has the bit false.
- Step 3 is A and B together. Coverage proves the check passes on every supported key. A call
  site that ignored its flag would make the check fail with the statement named, which is a
  finding for the bug register. The audit by reading (register G1) predicts it passes.

**Refined for round 4** (§18.4), after reading the real call sites again:

- While clean, every variable counts as a flag, since the statement "zero if a call has
  diverged" is empty. After a flag call only the call's own variable is one.
- `x := 0` and `x := y` with `y` a flag make `x` a flag. `batch_invert` begins with
  `ret := success` and `if iszero(ret) { leave }`.
- `if iszero(x) { … }` with `x` a flag: the path that skips the body is clean. When the body
  ends in `leave` or `revert`, that is the only path that continues.
- A site is a number that the check assigns in program order, not a construct and a loop index.
- With one code type the rule of step 2 is not proved again per construct: the one soundness
  theorem is stated for both worlds.

## 4. The Yul layer

Reused as is: `YulSemantics.Step`, `EVM.Op`, `EvmState` (memory is `Nat → UInt8`), `loadWord`,
`storeWord`, `readBytes`, the oracle `env.keccakOf`, `Bridge.Dialect c g`, and the WP engine
`wpE/wpS/wpSS/wpL`.

Two facts about the existing engine shape the design:

- `wp_sound` says every run ends in the postcondition. `wp_exists` says a run exists. Both are
  proved. `wp_exists` needs the built-in transformer to be live, which holds for the functional
  transformer `Bfun` (`Bfun_live`) and fails for the open one (`Bopen_not_live`).
- So precompiles and gas are functions here, and one WP proof gives both directions.

```lean
/-- Every run ends in `Q`, and a run exists. -/
def Triple (funs : FunEnv D) (V : VEnv D) (st : EvmState) (code : Block EVM.Op)
    (Q : VEnv D → EvmState → Outcome → Prop) : Prop :=
  (∀ V' st' o, ExecStmts D funs V st code V' st' o → Q V' st' o) ∧
  (∃ V' st' o, ExecStmts D funs V st code V' st' o ∧ Q V' st' o)

theorem Triple.of_wp (h : wpSS D (Bfun c g cf gf) C n funs V st code Q) : Triple funs V st code Q :=
  ⟨wpSS_sound _ _ _ (Bfun_sound hc hg) hC h, wpSS_exists (Bfun_live hc hg) hC' h⟩
```

Every block contract is a `Triple`. The "accepts if and only if" of §2.4 follows: the existence
half gives one direction and the all-runs half gives the other.

The two halves are not independent. With precompiles and gas as functions the dialect is
deterministic (`dialect_deterministic`), so a run that ends in `Q` forces every run to end in `Q`.
A rule can therefore be proved in one half only. Which half is cheaper for loops and call
summaries is a question for the prototype.

Counted loops get one rule, with the invariant indexed by the iteration:

```lean
theorem Triple.forCount (n : Nat) (Inv : Nat → VEnv D → EvmState → Prop)
    (hinit : Triple funs₀ V st init fun Vi sti o => o = .normal ∧ Inv 0 Vi sti)
    (hcond : ∀ i Vi sti, Inv i Vi sti → condIs Vi sti c (decide (i < n)))
    (hbody : ∀ i Vi sti, i < n → Inv i Vi sti →
        Triple funs₀ Vi sti (body ++ post) fun V' st' o => o = .normal ∧ Inv (i + 1) V' st')
    (hrest : ∀ Vn stn, Inv n Vn stn → Triple funs (restore V Vn) stn rest Q) :
    Triple funs V st (.forLoop init c post body :: rest) Q
```

It is built on the existing `allRuns_for_cons_wp_count` and an existence twin. A variant with an
early `revert` in the body covers the range-check loops.

Yul functions (`scalar_inv`, `squeeze_to`, `batch_invert`, …) are proved once and registered in
the call-summary table `C`, so a caller's proof never steps into them.

## 5. The code type, its meaning and its check

This section is the design that prototype rounds 3, 4a and 4b tested on real contract code
(§18.3 to §18.5). The generator's output is a value of one type. Three functions are defined on
it, and two theorems connect them.

| | What it is | Who uses it |
| --- | --- | --- |
| `ACode` | Yul statements with annotations | the family builders (`Ir/Blocks`) |
| `emit` | drops the annotations and gives the Yul tree | the printer; `lowering` |
| `sem` | what the code computes, as a function on a store | `algebra` |
| `check` | a static analysis that the annotations are right | `gen`; `coverage` |
| `sound` | if `check` accepts, every run of `emit` ends as `sem` says | proved once |
| `check_mono`, `Acc` | tools to prove that `check` accepts for every input | `coverage` |

### 5.1 Layout and store

```lean
structure Region where
  base  : Nat          -- byte address
  words : Nat          -- length in 32-byte words

inductive Slot
  | mem (r : RegionName) (i : Nat)   -- word i of a named region
  | var (x : String)                 -- used for one cell only: the failure ghost (§5.6)

abbrev Store := Slot → U256
abbrev Vars  := List (String × U256)   -- the Yul variables in scope, innermost last
```

- A store holds raw words, not field elements: the lowering theorem also describes runs on
  malformed input.
- Yul variables are not in the store. They are a list that the meaning carries, with Yul's
  scoping.
- A variable that holds an address or a calldata offset (`buf_len`, `proof_cptr`) is an ordinary
  variable. The check knows its value statically (§5.5), so the meaning never needs it.

### 5.2 Why the layout is not injective

Byte identity forces the Rust layout, and that layout reuses bytes on purpose:

| Bytes | Used as |
| --- | --- |
| from `0x80` | transcript buffer, then PCS pairing scratch, then return frame |
| `0x100`, `0x300` | accumulator batch frame, final pairing frame |
| after the commitments | selector buckets and batch-inversion scratch |
| the quotient scratch | quotient state, then the final MSM frame |
| from `X_N_MPTR` | the Lagrange table, over slots written later |

So "all slots are disjoint" is false. Instead the check tracks, at each program point, the set of
slots whose memory word currently holds the store's value (the *meaningful* slots). A write to a
slot removes every slot of another region that shares a byte with it.

### 5.3 The code type and its erasure

```lean
inductive ACode
  | letE   (x : String) (e : AExpr)
  | assign (x : String) (e : AExpr)
  | store  (a : AExpr) (r : RegionName) (i : Nat) (e : AExpr)       -- mstore(a, e); a is r[i]
  | copyCd (dst : AExpr) (r : RegionName) (i : Nat) (src : AExpr) (w : Nat)
  | copyM  (dst : AExpr) (r : RegionName) (i : Nat) (src : AExpr) (r' : RegionName) (i' w : Nat)
  | revert0
  | block  (body : List ACode)
  | ifNZ   (c : AExpr) (body : List ACode)
  | forN   (n : Nat) (init : List ACode) (c : AExpr) (post body : Nat → List ACode)
  | call   (decl : Bool) (rets : List String) (f : String) (args : List AExpr) (inst : List ACode)
  | leave
  | callRevert (site : Nat) (io : CallIO)                           -- precompile call, two statements
  | callFlag   (site : Nat) (x : String) (io : CallIO)              -- precompile call, two statements
  | ret    (a : AExpr) (r : RegionName) (i : Nat)                   -- return(a, 0x20)
  | switch (e : AExpr) (n : Nat) (key : Nat → Nat) (arm : Nat → List ACode)  -- on a known value (§7.1)
  | codeCopy (a dst : AExpr) (w : Nat)                              -- the key load (§7.1)
```

Two expressions belong to the same addition (§7.1): `rom o a w`, a read of the read-only
region that carries the word it reads, and `ext o a`, `extcodesize` or `extcodehash`. An
earlier constructor `opaque id`, a reference to a table of hand-proved blocks, was removed on
2026-12-22 (§5.7).

The annotations, and what erasure does with them:

| Annotation | Says | Erased to |
| --- | --- | --- |
| `r`, `i` on `store` and the copies | the address expression is word `i` of region `r` | nothing |
| `n` on `forN` | the loop runs exactly `n` times | nothing |
| `body j`, `post j` | the annotations of iteration `j` (slot indices move) | `body 0`, `post 0` |
| `inst` on `call` | the helper's body annotated for this call site | nothing: the helper is printed once |
| `site` | the number of this precompile call in program order | nothing |

- The check requires that every `body j` erases to the same Yul as `body 0`, and every `inst`
  to the helper's printed body. So the annotations cannot change what is printed.
- The two call constructs each erase to the two statements the generator always emits together.
  All 18 `staticcall` occurrences of the deployed contract have one of the two shapes, so
  `gas()` and `returndatasize()` are not expressions of the IR.
- `keccak256` over whole words of a region is an expression.

```lean
def ACode.emit : ACode → List (Stmt EVM.Op)
  | .store a _ _ e => [.exprStmt (.builtin .mstore [a.toYul, e.toYul])]
  | .forN _ init c post body =>
      [.forLoop (emitL init) c.toYul (emitL (post 0)) (emitL (body 0))]
  | .callRevert _ io => [.cond (.builtin .iszero [io.scYul]) [revertYul],
                         .cond (.builtin .iszero [io.lenYul]) [revertYul]]
  | .callFlag _ x io => [.assign [x] io.scYul, .assign [x] (.builtin .and [.var x, io.lenYul])]
  …
```

### 5.4 The meaning

```lean
inductive Res
  | next (V : Vars) (σ : Store) | leave (V : Vars) (σ : Store)
  | reject | returned (w : U256) (σ : Store)

abbrev Precompiles := U256 → List UInt8 → Option (List UInt8)
abbrev Oracle := Nat → Precompiles        -- behaviour of the precompiles at each call site

def ACode.sem (C : Ctx) (env : ExecEnv) (ω : Oracle) : ACode → Vars → Store → Res
```

- A total function, by structural recursion. `forN` runs its `n` iterations with `forIter`.
- It never evaluates an address and never evaluates a loop condition. `store a r i e` sets slot
  `r[i]` to the value of `e`; the address `a` is the check's business.
- A call at site `s` asks `ω s`. A failed `callRevert` is `reject`. A failed `callFlag x` sets
  `x` to 0 and the ghost cell to 1 (§5.6).
- `env` gives the calldata and the hash function. The hash is a parameter (ADR 0004).

### 5.5 The check

```lean
structure SState where
  ns    : List String              -- the variables in scope
  K     : List (String × U256)     -- variables whose value is known statically
  D     : DSet                     -- the meaningful slots
  clean : Bool                     -- no failed call is untested
  flags : List String              -- variables that are 0 if a call has failed untested

def ACode.check (C : Ctx) (fs : Option (List String)) (S : SState) : ACode → Except CErr CRes
```

The check walks the code once, as a partial evaluator over `SState`. `CRes` holds the state at
the normal exit and the state at a `leave`, each optional. An error names the path to the
statement and the reason.

| Construct | What the check requires |
| --- | --- |
| any expression | its variables are in scope; each memory read is of a meaningful slot at a statically known address |
| `store a r i e` | `a` is statically known and equals the address of `r[i]`; then `r[i]` is meaningful and overlapping slots of other regions are not |
| `forN n …` | at each of the `n` loop heads the condition is statically known and non-zero, and zero after the last; each iteration erases as iteration 0 |
| `ifNZ` | both paths are checked and the states are joined: a value is known if known and equal on both, a slot is meaningful if meaningful on both |
| `call` | the instance erases to the helper's body; the instance is checked at this call site's state |
| `callRevert`, `callFlag` | the input slots are meaningful; the output slots become meaningful |
| `callFlag x` | no failure is untested (`clean`); afterwards `x` is the flag |
| `ret` | no failure is untested |

**Flags** (for `failure_monotone`, §3.3). After `callFlag x` the state is not clean and `x` is a
flag. Assigning `0`, a flag, or `and` with a flag keeps the property. `if x { … }` with `x` a
flag makes the body clean, `if iszero(x) { revert }` or `{ leave }` makes the rest clean. A
helper call keeps the caller's flags if the helper's instance makes no flag call.

**The set of meaningful slots** is a list of address intervals, each with an owner. Rounds 3
and 4 used two lists of slots; round 4b found that joining them could double their length
(§18.5). The design below replaces them (decision 24; in the tree since 2026-12-21).

```lean
/-- The bytes `[lo, hi)` were written. `own = some r`: they hold slots of region `r` with their
    store values. `own = none`: they hold nothing the store knows. -/
structure DEntry where
  lo : Nat
  hi : Nat
  own : Option RegionName

structure DSet where
  entries : List DEntry        -- kept sorted and disjoint, neighbours with one owner merged

/-- Slot `r[i]` is meaningful: every entry that overlaps its 32 bytes is owned by `r`.
    A byte in no entry was never written, and is meaningful for every region. -/
def DSet.has (L : Layout) (D : DSet) (r : RegionName) (i : Nat) : Bool

/-- After a write that gives the `w` slots `r[i], …, r[i+w-1]` their store values:
    cut that byte range out of every entry, then insert it with owner `r`. -/
def DSet.write (L : Layout) (D : DSet) (r : RegionName) (i w : Nat) : DSet

/-- Meaningful on both paths: merge the two lists. An entry in both is kept once. Where two
    entries overlap with different owners, the overlap gets no owner. -/
def DSet.join (D₁ D₂ : DSet) : DSet

/-- The slots that touch `[lo, hi)` are not meaningful: cut, then insert with no owner.
    The generator's entry state is `Layout.entryD 0x80 base`, two kills (§12.1). -/
def DSet.kill (D : DSet) (lo hi : Nat) : DSet
```

Every write in the check is a run of consecutive slots of one region (`mstore`: one slot;
`calldatacopy`, `mcopy`, a call's output: `w` slots), so `write` takes a run.

Three points make this cheap to prove.

- **One notion carries every proof**: byte `a` is *bad for* `r` when some entry contains `a` and
  is not owned by `r`. A slot is meaningful exactly when none of its bytes is bad for its region.
- **Each operation is correct for any list.** Cutting removes a byte range from the bad bytes.
  Inserting an entry adds its bytes for the other regions. Merging two neighbours with one owner,
  or replacing an overlap of two owners by an entry with no owner, changes no byte's status.
  Sorting and disjointness keep the list short; no theorem needs them.
- **The three closed forms are the ones the proofs already use**, so nothing outside the
  definition file changes except the spelling of a run:

```lean
theorem DSet.has_all   : DSet.all.has L r i = true
theorem DSet.has_write : (D.write L r₀ i₀ w).has L r i =
    ((r == r₀ && decide (i₀ ≤ i ∧ i < i₀ + w)) ||
     (D.has L r i && (decide (w = 0) || ivDisjoint (L.addr r i, 32) (L.addr r₀ i₀, 32 * w))))
theorem DSet.has_join  : (D₁.join D₂).has L r i = (D₁.has L r i && D₂.has L r i)
theorem DSet.has_kill  : (D.kill lo hi).has L r i =
    (D.has L r i && (decide (hi ≤ lo) || ivDisjoint (L.addr r i, 32) (lo, hi - lo)))
```

The closed forms determine `has` after any sequence of operations. The check accepts the code
it accepted with the two lists, and one case more: a write of zero slots now changes nothing,
where the old set dropped the slots around its address. Such a statement writes no byte, so
accepting it is sound. (My first closed form for `write` had no `w = 0` case and was false
there; the implementing agent found the counterexample.)

**Measured** (2026-12-21, `formal/test/bench`, interpreted, every program accepted):

| Program | Statements checked | Entries at the end | Time |
| --- | ---: | ---: | ---: |
| straight line: stores, then reads | 40,001 | 1 | 0.19 s |
| a counted loop over two regions | 25,004 | 2 | 0.24 s |
| 14 conditionals in a row (the case of §18.5) | 43 | 14 | under 1 ms |
| 5,000 conditionals, each writing its own slot | 15,001 | 5,000 | 22 s |
| mixed, sized like the deployed verifier: 30 regions | 19,965 | 748 | 6.0 s |

The list has about one entry per maximal run in memory, not one per statement. Time is about
statements times entries, because each operation walks the whole list: that is what "correct
for any list" costs. It is linear when the list stays short and quadratic in the conditional
case. Faster operations would need theorems that assume the list is sorted; nothing needs
them yet.

**A separate lint** (unproved, 100 lines) reports each read of a slot that no earlier statement
wrote. The check cannot find these, because a slot read before any write holds whatever memory
held, which is a legitimate store value.

### 5.6 The invariant and the soundness theorem

```lean
/-- What ties a point of a run to the check's state `S` and the meaning's `(V, σ)`. -/
def Inv (L : Layout) (env : ExecEnv) (S : SState) (σ : Store) (V : Vars) (st : EvmState) : Prop :=
  V.map Prod.fst = S.ns ∧ S.ns.Nodup ∧ KOk S.K V ∧ DInv L S.D σ st.memory ∧
  st.halted = none ∧ st.env = env ∧ FlagInv S σ V

/-- Every run from `(V, st)` ends in `Q`, and a run exists. -/
def TT (funs) (V) (st) (code) (Q : VEnv → EvmState → Outcome → Prop) : Prop

theorem sound (W : World) (C : Ctx) : (x : ACode) → Sound1 W C x
```

In words, `Sound1 W C x` says: if the check accepts `x` from state `S` and the invariant holds
at `S`, then every run of `emit x` in world `W` ends in a state where the invariant holds at the
check's exit state, for the result `sem` gives under some admissible behaviour of the
precompiles; memory outside the layout's footprint is as it was at the start (`MemKeep`,
§12.1); and at least one run exists. A world fixes which behaviours are admissible:

| World | Precompile behaviour per site | Corollary |
| --- | --- | --- |
| ordinary | `P` everywhere | `holds_ordinary`: the run ends as `sem (ordinary P)` says |
| ordinary, `gas()` any word | `P` everywhere | `holds_ordinaryAny`: the same, in the world `Contract.Accepts` uses. The code reads `gas()` only to forward it to a call, and the call relations ignore it |
| may-fail | `P` or failure, chosen per site | `holds_mayFail`: the run ends as `sem (chosen P c)` says for some choice `c` |

**Failure monotonicity for any checked program.** The meaning sets a ghost cell when a flag
call fails. `FlagInv` says: if the state is clean the cell is clear; if the cell is set, every
flag variable is 0. Since `ret` requires a clean state, a returning run has the cell clear, and
the meaning with the cell clear does not depend on which calls were allowed to fail.

```lean
theorem failure_monotone_of_check … (h : checkL C none S 0 p = .ok R) … :
    -- a run in the may-fail world that returns `d`
    Step (mayFail P) … (emitL p) (.sres V' st' .halt) → st'.halted = some (.ret, d) →
    -- then in the ordinary world every run returns `d`, and one exists
    (∀ …, Step (ordinary P) … → o = .halt ∧ st''.halted = some (.ret, d)) ∧ ∃ …
```

### 5.7 Hand-proved blocks (removed)

Until 2026-12-22 the code type had a constructor `opaque id` that referred to a table of
blocks proved by hand against the Yul semantics, each owing three facts (`OpaqueOk` for
soundness, `OMono` for coverage, `OGhost` for failure monotonicity). The quotient interpreter
was the only candidate. Milestone M2 showed that it is checked code (§7.1, §18.10), so the
constructor, the table and the three obligations are deleted (PLAN.md §3, decision 51): 191
lines fewer, and `Ctx` is the layout and the helper table. Every theorem of §5.6, §5.8 and §9
lost the corresponding hypothesis and is otherwise unchanged.

### 5.8 Proving that the check accepts

`coverage` needs the check to accept the generator's code for every supported input, where loop
counts and addresses are symbolic. Evaluating the check is not possible there. The technique is
the usual one for an abstract interpreter:

```lean
/-- `S'` knows at least as much as `S`: same scope, more known values, more meaningful slots. -/
structure SLe (L : Layout) (S S' : SState) : Prop

theorem check_mono (C : Ctx) : (x : ACode) → Mono1 C x

/-- From any state that knows at least `S`, the check accepts `cs` and leaves at least `T`. -/
def Acc (C : Ctx) (fs) (S : SState) (cs : List ACode) (T : SState) : Prop :=
  ∀ S', SLe C.L S S' → ∃ R, checkL C fs S' 0 cs = .ok R ∧ R.lv = none ∧ OLe C.L (some T) R.nx

theorem Acc1.forN (T U : Nat → SState)       -- lower bounds before and after iteration j
    (hinit : Acc C fs S init (T 0))
    (hcond : ∀ j < n, … c is known and non-zero at T j) (hlast : … zero at T n)
    (hbody : ∀ j < n, Acc1 C fs (T j) (.block (body j)) (U j))
    (hpost : ∀ j < n, Acc1 C fs (U j) (.block (post j)) (T (j + 1))) … :
    Acc1 C fs S (.forN n init c post body) Tend
```

- The lower bounds `T j` are written by hand for a symbolic `j` and proved once, not per
  iteration. The states the check really computes differ from them; monotonicity bridges that.
- One triple per family builder. Triples compose by sequencing.
- A frame lemma (to be added) says the check does not change what it knows about a name the
  code does not assign. Without it each obligation re-proves that for every name.

Worked example, the loop that absorbs the advice commitments (deployed contract, lines 995 to
1010), for every count `n`:

```lean
def advLoopP (n t0 a0 : Nat) : ACode :=
  .forN n [.letE "end" (aadd (av "proof_cptr") (al (128 * n)))]
    (.op2 .lt (av "proof_cptr") (av "end")) (fun _ => []) (advBodyP t0 a0)

def advBodyP (t0 a0 j : Nat) : List ACode :=
  [.call false ["buf_len"] "common_uncompressed_g1" [av "buf_len", av "proof_cptr"] (g1I (t0 + 4 * j)),
   .copyCd (av "advice_walk") .adv (a0 + 4 * j) (av "proof_cptr") 4,
   .assign "advice_walk" (aadd (av "advice_walk") (al 0x80)),
   .assign "proof_cptr" (aadd (av "proof_cptr") (al 0x80))]

theorem advLoopP_accepts (L : Layout) (n p0 t0 a0 : Nat) (fs) (S : SState)
    (hP : AdvPre L S n p0 t0 a0) :
    ∃ R, (advLoopP n t0 a0).check (pC L) fs S = .ok R ∧ R.lv = none ∧ ∀ S', R.nx = some S' →
      S'.ns = S.ns ∧
      look S'.K "buf_len" = some (BitVec.ofNat 256 (L.addr .tr (t0 + 4 * n))) ∧ …
```

**Making a triple cheaper** (2026-12-21). The two loop examples cost 206 and 231 lines each
against 60 planned. Read line by line, a loop's proof spends its lines on five things: the start
of the loop, the condition, the body, the slot sets, and a readable corollary. Two changes
remove most of it.

- **Slot-set obligations are closed by automation.** With the interval map, `has` after a write
  is an exact formula (§5.5). Stated as a proposition, it turns every obligation of the form
  "these slots are meaningful after these writes" into linear arithmetic over slot indices and
  region bases, which `grind` closes:

  ```lean
  theorem DSet.has_write_iff : (D.write L r₀ i₀ w).has L r i = true ↔
      (r = r₀ ∧ i₀ ≤ i ∧ i < i₀ + w) ∨
        (D.has L r i = true ∧ (w = 0 ∨
          (L.region r).base + 32 * i + 32 ≤ (L.region r₀).base + 32 * i₀ ∨
          (L.region r₀).base + 32 * i₀ + 32 * w ≤ (L.region r).base + 32 * i))

  -- the advice loop's step, two runs each one point longer: 12 lines by hand before
  slots [advD]     -- intro; simp only [advD, DSet.has_write_iff, …, Layout.addr] at *; grind
  ```

  `DSet.has_kill_iff` and `DSet.has_join_iff` are the same for `kill` and `join`. The tactic
  `slots` closes all five slot-set obligations of the two loop examples. The four lemmas about
  runs (`run_add`, `run_comm`, `run_zero`, `has_run`) are deleted.
- **One rule for the common loop shape**,
  `for { let e := add(c, d·n) } lt(c, e) { post } { body }`. The rule proves the start, the
  condition and the exit once. What is left per loop is one exact evaluation of the check of
  the body and the post block at a symbolic iteration, the values of the cursors after it, and
  the slot set (the line above).

  ```lean
  /-- The bound at the head of iteration `j`: the cursor `c` is `p0 + d·j`, the bound's name
      `e` is `p0 + d·n`, the other loop names are as `E j` says, names outside `N` keep what
      `S` knows, the meaningful slots are `Dj j`. -/
  def cursorQ (S : SState) (c e : String) (p0 d n : Nat) (N : List String)
      (E : Nat → List (String × U256)) (Dj : Nat → DSet) (j : Nat) : SState

  theorem Acc1.forCursorPost … (hc : c ∈ S.ns) (he : e ∉ S.ns)
      (hKc : look S.K c = some (BitVec.ofNat 256 p0)) (hov : p0 + d * n < 2 ^ 256) (hd : 0 < d)
      (hEN : ∀ j, ∀ p ∈ E j, p.1 ∈ N ∧ p.1 ∈ S.ns)
      (hE0 : ∀ p ∈ E 0, look S.K p.1 = some p.2) (hD0 : DLe C.L (Dj 0) S.D)
      (hA : ∀ j, ∀ y ∈ assignsL (body j) ++ assignsL (post j), y ∈ N ∧ y ≠ e)
      (hstep : ∀ j, j < n → ∃ T1 T2,
        (ACode.block (body j)).check C fs (cursorQ S c e p0 d n N E Dj j) = .ok ⟨some T1, none⟩ ∧
        (ACode.block (post j)).check C fs T1 = .ok ⟨some T2, none⟩ ∧
          T2.ns = e :: S.ns ∧ look T2.K c = some (BitVec.ofNat 256 (p0 + d * (j + 1))) ∧
          (∀ p ∈ E (j + 1), look T2.K p.1 = some p.2) ∧ DLe C.L (Dj (j + 1)) T2.D) :
      Acc1 C fs S (.forN n [.letE e (.op2 .add (.var c) (.lit (d * n)))]
        (.op2 .lt (.var c) (.var e)) post body) ⟨S.ns, …, Dj n, false, []⟩
  ```

  `Acc1.forCursor` is the case of an empty post block. `0 < d` is needed: with a zero stride
  the condition is false at the first iteration whatever `n` is.

In the tree since 2026-12-21 (`Proofs/Coverage/Cursor.lean`, 245 lines with its documentation;
built from deleted outputs by the coordinator, standard axioms). Both loop examples are
re-derived from it with unchanged statements:

| Loop | Lines before | Lines now |
| --- | ---: | ---: |
| advice commitments (no post block), triple only | 132 | 75 |
| the same with its readable corollary | 184 | 118 |
| instances (post block moves the cursor), triple only | 136 | 82 |

The counts include docstrings and the definition of the end state. They leave out what both
versions share: the hypotheses on the start state (25 lines for the advice loop) and the fact
that every iteration erases to the same Yul (12 lines). The triple is at the target of 80
lines per loop; with the shared parts a loop costs about 110.

### 5.9 Proving facts about the meaning

`algebra` needs to know what `sem` computes, for symbolic counts. Two rules for `forIter`, and
one lemma per helper, are enough:

```lean
/-- Invariant rule: iterations that do not reject or leave. -/
theorem forIter_inv (step) (I : Nat → Vars → Store → Prop) : …

/-- Exact rule: iteration j goes from state j to state j+1 if `P j`, and rejects if not. -/
theorem forIter_exact (step) (FV : Nat → Vars) (Fσ : Nat → Store) (P : Nat → Prop) … :
    forIter step k i (FV i) (Fσ i) =
      if (∀ j, i ≤ j → j < i + k → P j) then .next (FV (i + k)) (Fσ (i + k)) else .reject
```

The same loop, for every `n`:

```lean
theorem advLoopP_sem … (hc : p0 + 128 * n < 2 ^ 256) :
    (advLoopP n t0 a0).sem C env V σ =
      if ∀ j < n, g1Ok env.calldata (p0 + 128 * j) then
        .next (advF V b aw p0 n) (advStore env.calldata σ p0 t0 a0 n)
      else .reject
```

So the loop rejects exactly when one of the `n` points fails the helper's checks, and otherwise
leaves a store given in closed form. No Yul appears in the statement or the proof.

### 5.10 What was measured

| | Lines | Time |
| --- | --- | --- |
| Type, erasure, meaning, check, soundness, calls, both worlds, flags, failure monotonicity | about 5,700 | 31 s to build |
| Check is monotone; triples; loop rule | 1,532 | under 2 s per file |
| Acceptance of one loop for every count | 185 to 240 in the prototype; **206 and 231 in the main tree with the frame lemma**, not the 60 expected | under 1 s |
| Meaning of one loop for every count | 50 to 70 | under 1 s |
| Meaning rules | 176 | |
| Check of real code by the kernel | | 0.1 to 0.7 s per excerpt of 60 to 100 lines |
| Check of 20,000 executed statements: compiled | | 1.3 s |
| Check of 20,000 executed statements: kernel | | 35 s and 10 GB at best; not feasible with many joins |

The kernel figures do not bind the proofs: `coverage` is proved with triples, and the check of
the deployed contract's code is run compiled, as a test (PLAN.md §3, decision 25).

Main tree after the merge of rounds 4a and 4b (§18.6): `Ir` 1,634 lines, `Proofs/Yul` 1,872,
`Proofs/Lowering` 3,325, `Proofs/Coverage` 2,734, `Proofs/Algebra/Rules` 185, examples 2,214.
The whole tree builds from deleted outputs in 51 s.

## 6. Block inventory

Read from the Rust generator for the v1 profile: 32 block kinds on the `verifyProof` path. F means
fixed up to constants, K means the shape depends on the key or configuration.

| # | Block | Shape | Loops | Precompile | Package |
| --- | --- | --- | --- | --- | --- |
| 0 | solc dispatcher and ABI decoding | F | | | A (shell model) |
| 1 | ABI shape guard | F | | | A |
| 2 | read immutable `vk`, bind `r`, `success` | F | | | A |
| 3 | code length and code hash check, `extcodecopy` | F | | | A |
| 4 | header consistency, certificate hash | F | | | A |
| 5 | proof length, instance count, trailing bytes | F | | | A |
| 6 | accumulator decode and validation | K | 7-limb loops | `0x0c` twice | G |
| 7 | transcript init, absorb key digest | F | | | B |
| 8 | absorb identity point | F | | | B |
| 9 | absorb instance count and instances | K | counted | | B |
| 10 | per user phase: read G1s, squeeze challenges | K | counted | | B |
| 11, 13, 16, 17, 18, 19, 20, 22 | squeezes; with truncated challenges, `x3` is then masked to 128 bits | F | | | B |
| 12, 14, 15, 16, 17 | G1 read loops: lookup multiplicities; per lookup one helper loop and one accumulator loop; permutation, trash, quotient limbs | K | counted | | B |
| 18 | evaluation loop (§5.6) | K | counted | | B |
| 21 | `q_eval` loop, keeps a calldata cursor | K | counted | | B |
| 23 | parser end checks | F | | | B |
| 24 | Lagrange and instance evaluation | K | 5 counted | `0x05` | C |
| 25 | quotient prologue, `y` power table | K | counted | | D |
| 26 | inline identity prefix (first 4 gates) | K | none | | D |
| 27 | quotient interpreter | K | bytecode | | M2 |
| 27a, 27b, 27c | native permutation, lookup, heavy gates | K | counted | | D |
| 28 | trash suffix | K | counted | | D |
| 29 | selector tails, store the negated numerator | K | | | D |
| 30 | linearization scalars | K | `k` squarings | | E |
| 31.1 to 31.3 | rotation points, `x1` powers, evaluation sets | K | counted | | F |
| 31.4 | `f_eval` by Horner | K | | `0x05` per set | F |
| 31.5 | fused final MSM | K | | `0x0c` | F |
| 31.6 | pairing inputs | F | | `0x0c`, `0x0b` | F |
| 32 | accumulator pairing batch | F | | `0x0c`, `0x0b` | G |
| 33 | final pairing, the last of seven places where `success` is tested | F | | `0x0f` | G |
| 34 | return `true` | F | | | A |

This table groups the blocks by proof package; some numbers appear in two rows. The ordered
list, block by block with template lines, is `generator-inventory.md` §4 (2026-12-21), which
also corrected three rows above. The accumulator decode helpers are printed even when no
accumulator is configured (register E4).

Helpers proved once as call summaries: `scalar_inv`, `common_word`, `common_uncompressed_g1`,
`squeeze_to`, `batch_invert`, `ec_pairing`, the accumulator loaders, `q_pow5`, `q_limb7`,
`q_limb7_wide`.

Facts the block lemmas must respect:

- `verifyProof` has two `assembly` blocks with the Solidity statement `address vk = AUTHORIZED_VK;`
  between them.
- No point is checked to be on the curve when read. Every caller point reaches a `0x0c` call or
  the pairing before acceptance, and the generator checks that at generation time.
- The accumulator block runs before the instance range check.
- `success` is tested by `if iszero(success) { revert(0, 0) }` in seven places: three while
  the key is loaded, two in the parser, one after the Lagrange block, one after the final
  pairing.
- The pairing-batch domain tag is a 29-byte literal, not 32. The meaning uses the exact literal.
- The Lagrange code assumes at least two negative rotations.

## 7. Quotient numerator

### 7.1 Interpreter: checked code over a program known at generation

Designed 2026-12-21 (PLAN.md §3, decision 47). Milestone M2 passed on 2026-12-22: the design is
proved in the prototype on the pin's text (§18.9, §18.10), and its core is in the main tree.
An earlier version of this section planned a proof of the loop against the Yul semantics, with
a precondition on the program region. It is replaced for the three reasons given with the
decision. The sketches below give the shape; the names as built are in §18.10.

The bytecode and constants are data in the verifying-key contract, copied to memory by block 3.
The generator knows them. The check (§5.5) already decides a loop's condition and an `if`'s
condition from the values it knows. So the interpreter is built as ordinary code:

```lean
inductive QInstr
  | pushConst (slot : Nat) | pushMem (ptr : Nat) | pushToken (t : Token) (off : Nat)
  | add | mul | neg | pow5
  | foldMain | foldSelector (idx gap : Nat)
  | accAddConst (slot : Nat) | accMulConst (slot : Nat) | accAddMem (ptr : Nat) | accMulMem (ptr : Nat)
  | accAddProd (l r : Nat) (c : Nat) | affineSum (lin : List (Nat × Nat)) (prod : List (Nat × Nat × Nat))
  | lin7 … | bilin7Row … | bilin7Pairwise … | modarith7 …
  | nativePermutation | nativeLookup | nativeIdentity (i : Nat)

def QInstr.encode : QInstr → List UInt8

/-- Prologue, a loop of `prog.length` iterations, epilogue. Iteration `k` is the same Yul for
    every `k` (the `switch` with all used arms); its annotations are those of instruction `k`. -/
def interp (cfg : QvmCfg) (usage : OpUsage) (prog : List QInstr) : List PCode

/-- Stack discipline as in Rust's offline check, and every address read is a defined slot. -/
def Qvm.wf (cfg : QvmCfg) (S : SState) (prog : List QInstr) : Bool

theorem interp_accepts (h : Qvm.wf cfg S prog = true) (hu : prog.ops ⊆ usage) :
    Acc C fs S (toACodeL (interp cfg usage prog)) (interpPost S prog)

theorem interp_sem (h : Qvm.wf cfg S prog = true) … :
    semL C env ω V σ (toACodeL (interp cfg usage prog)) = .next (V', Qvm.run cfg prog σ)
```

What the check needs for this, added to the core once:

| Addition | Erases to | Value or meaning | The check asks |
| --- | --- | --- | --- |
| read-only region, in the layout: its name and its words | — | — | no write is annotated with it, except the load |
| `rom o a w` (expression) | `mload(a)` under `o`: the word, `byte(0, ·)` or `shr(8(32−k), ·)` | the word `w` | `a` is known; the leading bytes that `o` uses are defined bytes of the region and give `w`. `a` need not be aligned |
| `switch e cases default` | `switch` | the arm selected by the value of `e` | `e` is known; only the selected arm is checked |
| key load | `extcodecopy(vk, VK_MPTR, 1, n)` | writes the region's words | the address is the designated variable, which the code never assigns; the destination is the whole region; afterwards its words are defined |
| `extcodesize`, `extcodehash` (expressions) | themselves | read from the chain state | — |
| fixed tables, in the layout: a name and its words each (PLAN §3 decision 62) | — | — | a word of a table is only stored with the table's value; no other write is annotated with it. `rom .word a w` also reads a stored table word |

- **The fixed tables** have the matching clause `TabMem`: each meaningful word of a table has the
  table's value in the store. They serve the opening, which stores the addresses of the
  evaluations it reads and then loads through them, `mload(mload(p))`.
- **The invariant** (§5.6) gains one clause: each word of the read-only region that the static
  state calls defined holds the content the layout gives. A write to another region that
  overlaps it removes the words from the defined set, as for every region (§5.2), so the
  clause survives.
- **The hypothesis on the chain state** is a second clause of the invariant, `RomVar`: where
  the key's variable is in scope, it holds an address whose code, after its first byte, is
  the payload. The address is not known at generation (it is an immutable set at
  deployment). `Linked` (§2.6, §12) gives the clause at entry, and it survives because the
  check refuses any assignment to that variable.
- **The payload must continue 32 bytes after the program**, because the program is read with
  whole-word loads. It does for every key with a commitment; `Qvm.wf` requires it.
- **One iteration.** The registers `q_pc`, `q_end`, `q_sp`, `q_has_top` have known values at
  every instruction; `q_top` does not. `byte(0, mload(q_pc))` is `byte(0, rom q_pc w)`, so
  the opcode is known and `switch` selects the arm. Operands are known the same way, so a
  pointer operand's `mload` carries the slot it reads and an inner loop (the affine sum) has a
  known count.
- **No decoder.** Nothing reads the bytes back into instructions: the builder writes the
  annotations from `prog`, and the check compares them with the bytes.
- **Compound instructions** (`modarith7`, `affineSum`, `lin7`, `bilin7Row`, the run forms):
  each has its meaning as a closed form in the reference interpreter `Qvm.step`, and the
  compiler pass that emits it is proved against that closed form (§7.4). An earlier version
  planned a theorem per instruction equating it with an expansion into basic instructions;
  for `modarith7` the closed form is the shorter statement, since its value already is a sum
  over its blocks (PLAN.md §3, decision 55).
- **What is proved about the interpreter, and why both halves.** The meaning theorem
  (`block_sem`: the block computes `Qvm.run prog`) serves `Algebra`. The acceptance theorem
  (`block_ok`: the check accepts the block for every program `Qvm.wf` accepts) serves
  `Coverage`. `Lowering` needs neither: it follows from the check having accepted the block
  when the generator ran.
- **The deployed set first.** The deployed Nightfall interpreter has eleven of the template's
  31 arms, and its program uses four of the five loop groups of `modarith7` (§18.10). Those
  are proved first; the generator fails on a program that needs another arm.
- **Arms generated per circuit** (native permutation, lookup, gates) are ordinary code inside
  their arm.

### 7.2 The fold invariant

Identity order is the Rust order: gates, permutation, lookup, trash. After global identity `i`:

- main accumulator `A = Σ_{j ≤ i, main} e_j · y^(i−j)`;
- each selector bucket `B_s = Σ_{j ≤ ℓ, target s} e_j · y^(ℓ−j)`, where `ℓ` is the bucket's last
  identity so far.

Every identity multiplies `A` by `y`. A selector identity then updates its bucket with `y^gap`
from a table. After the stream each bucket is multiplied by `y^(N−1−ℓ)`. This invariant is the
content of the quotient stage of the algebra theorem.

### 7.3 Choices that cannot produce wrong code

The Rust emitter decides on printed text: a subexpression cache keyed by strings, a peephole that
rewrites chains into `q_limb7` calls, a knapsack that estimates gas by counting substrings such as
`mulmod(`. Byte identity needs those decisions reproduced exactly. Correctness must not depend on
them. So they are ported as a program over primitives that are each meaning-preserving:

```lean
/-- A Yul variable and the expression it holds. Creating one is the only way to emit a `let`. -/
structure Bound where
  name : Ident
  den  : FExpr

def EmitM.bind (e : FExpr) : EmitM Bound          -- prints `let v := <e>`, returns the variable
def EmitM.limb7 (xs : Vector Bound 7) (wide : Bool) : EmitM Bound   -- den is the weighted sum

theorem EmitM.sound (m : EmitM α) : every variable it bound holds `den.evalW σ` after its lines run
```

The ported heuristic decides when to call `bind` and what to reuse. It cannot print a line whose
variable holds anything other than its `den`. The set of natively compiled gates is plain data:
any set is correct.

### 7.4 The compiler from identities to the program

Decided 2026-12-22 (ADR 0008; PLAN.md §3, decisions 50, 52 and 55). The Rust compiler is
about 6,900 lines in three files; `quotient-compiler-inventory.md` describes it pass by pass.
The Lean port is proved, and it is not a mirror of the Rust code: it is a sequence of small
passes, each with one statement, each definition citing the Rust lines it reproduces.

**What reaches the compiler.** Gate identities only. The permutation and lookup arguments are
single native instructions whose bodies are generated Yul; the trash argument is Yul after
the loop. Their parsed trees enter the on-chain certificate hash, which matters for byte
identity and not for correctness.

| Pass | Definition | Statement |
| --- | --- | --- |
| Lowering of expressions | the compiler's expression type, from the circuit's `Expression` | its value is the reference's `Expression.evaluate` under the verifier's callbacks |
| Affine normal form | a constant and an ordered list of (coefficient, term) | the value of the list is the value of the tree; grouping, zero removal and sorting keep the sum |
| Constant table | slots for pooled constants | slots only grow; an old slot keeps its value |
| Shape recognisers and `modarith7` | blocks of seven limbs, rows, memory terms, products; the greedy loop | blocks found plus terms left equal the total; the instruction's closed form is the expression's value |
| Emission | instructions for an expression | running them pushes the expression's value, leaves the rest of the stack, and the code is well-formed (the textbook theorem for a compiler to a stack machine) |
| Folding | `fold_selector`, the gaps, the tails | each bucket after its tail is the reference's group of identities (§7.2) |
| Plan | which gates are bytecode, which native; the order | the run of the program is the fold over the bytecode items, for any choice |
| Choice | the native-gate selection, ported exactly | only: the indices are valid, distinct and in order |
| Native gate code | the line emitter, its reuse cache, the limb fusion (§7.3) | each bound name holds its denotation |
| Permutation, lookup, trash blocks | the generated loops | they write the reference's identities |

- **Compile to a list of instructions in `Except`, then encode.** Every Rust `expect` and
  assertion becomes a named error, so operand widths and counts follow from success.
- **Well-formedness comes from the emission theorem**, which is what makes `Coverage` a
  theorem for the interpreter: the compiler only emits programs `Qvm.wf` accepts.
- **The normal form is a device of the proof.** The order of emission stays Rust's, and the
  list in tree order decides which block is found first.
- **Recognisers the deployed program does not use are still ported**, because they run first
  and decide the output; where their fused form is not yet proved they return an error.
- **Byte identity of the passes' output with Rust's** is tested against the Rust generator
  (the toolchain is installed), never proved (ADR 0002).

## 8. Multi-open

The Rust generator computes the grouping into point sets, the rotation list, the `x1` power count
and the final MSM terms while it prints, twice, with scalars as strings. Here it is a value:

```lean
structure OpeningSchedule where
  rotations : List Int                                  -- sorted, distinct
  sets      : List PointSet                             -- sorted by (size, first occurrence)
  nbX1Pow   : Nat
  msm       : List MsmTerm                              -- in emission order; f_com last

structure PointSet where
  points : List Nat                                     -- indices into rotations
  comms  : List (ComSource × List EvalSource)           -- identity | plain ptr | linearization
  rolled : Bool                                         -- loop form or unrolled form

inductive ScalarExpr
  | x1pow (i : Nat) | x4pow (s : Nat) | mul (a b : ScalarExpr)
  | oneMinusXn | xSplitPow (k : Nat) | selectorAcc (k : Nat) | qEval (s : Nat)
```

The schedule is built by a function proved to produce the grouping of
`construct_intermediate_sets`, so this choice is verified, not free. Emitters read it and derive
nothing.

## 9. The generator

```lean
def gen (H : Hash) (I : GenInput) : Except GenError Artifacts := do
  let plan ← Plan.build H I                 -- ported choice functions, both layout fixpoints
  let prog := plan.toProg                   -- total: every plan gives a program for this key
  unless prog.wf plan.layout Plan.initialSlots do throw .layoutUnsafe
  let cst := Shell.wrap plan (prog.emit plan.layout)
  pure { verifierSol := cst.print, vkSol := (VkContract.cst plan).print,
         prog, layout := plan.layout, payload := plan.payload }
```

- **Correctness reads** the plan's code, `emitL`, the check `checkL` and the meaning `semL`. It
  never reads a heuristic.
- **Byte identity reads** everything, including the ported heuristics and the hash `H`.
- **Text** (decision 42). One printer, on one tree. `Cst` is a Yul syntax tree that also keeps
  what the Rust output's bytes depend on; `Cst.lines` prints it; `Cst.toAst` drops the
  decorations and gives the Yul of the semantics. Builders do not write the tree and the code
  separately. They write one value of a decorated mirror of the code type, which erases both
  ways:

  ```lean
  inductive NumFmt | dec | hexEven | hexMin | name (s : String)   -- how a literal is written
  inductive Trivia | comment (s) | blank | shifted (k) (s) | spaces (k)   -- lines that erase
  inductive ForLayout | line | lineSp | broken | tall | flat      -- the five `for` layouts

  inductive CExpr | lit (c : Nat) (f : NumFmt) | var x | builtin op args | call f args
  inductive Cst
    | letDecl xs e | assign xs e | expr e | block body | cond c body (flat : Bool)
    | forLoop init c post body (lay : ForLayout) | funDef name params rets body | leave
    | trivia (t : Trivia)                      -- a list item that erases to no statement
    | post (gap : Nat) (s : String) (c : Cst)  -- `gap` spaces and `// s` after c's last line

  inductive PCode      -- the constructors of `ACode`, with `PExpr` (a format on each literal),
    | …                -- layout flags, and:
    | pre (t : List Trivia) (c : PCode) | post (gap : Nat) (s : String) (c : PCode)

  def PCode.toACode : PCode → ACode          -- drop the decorations: what every proof is about
  def PCode.toCst   : PCode → List Cst       -- drop the annotations: what is printed

  /-- The printed tree erases to the code's Yul. No hypothesis. -/
  theorem toAstL_toCstL (pcs : List PCode) :
      toAstL (toCstL pcs) = emitL (toACodeL pcs)
  theorem PFn.toAst_toCst (f : PFn) :
      toAstL f.toCst = [.funDef f.name f.params f.rets (emitL (toACodeL f.body))]
  /-- Code, helper definitions, code: the generator's shape is a main block (§12.1). -/
  theorem isBlockOf_of_trees (p₁ p₂ : List PCode) (fs : List PFn) :
      IsBlockOf (fs.map PFn.sig) (toACodeL p₁ ++ toACodeL p₂)
        (toAstL (toCstL p₁ ++ fs.flatMap PFn.toCst ++ toCstL p₂))
  ```

  So `A.main` is `toAstL` of the printed tree, and the facts `memory_safe` and `lowering` need
  about it come from these three theorems. Helper bodies that the code type cannot express are
  written as `Cst` directly.

  In the tree since 2026-12-21: `Ir/{Deco,Cst,PCode,Helpers}.lean`, `Ir/Blocks/`,
  `Gen/{ToCst,Print}.lean`, `Proofs/Text/Link.lean` (built from deleted outputs by the
  coordinator, 3,887 jobs; the theorems on standard axioms). The test
  `lake exe midfall-text-test <path to the deployed .sol>` prints nine pieces from such values
  and compares them with the deployed Nightfall verifier, read in place. All nine are
  byte-equal, and the test fails on a copy with one character changed:

  | Piece | Nightfall lines |
  | --- | --- |
  | advice read loop with its comments | 992 to 1004 |
  | `squeeze_to` | 414 to 425 |
  | the `x4` powers and `v` | 3197 to 3213 |
  | `scalar_inv` with its banner | 313 to 338 |
  | a block with a line of spaces | 1585 to 1607 |
  | a closing brace followed by a comment | 1313 to 1340 |
  | the third `for` layout | 1289 to 1297 |
  | `batch_invert`, written as `Cst` (92 lines of text from 69 of Lean) | 434 to 525 |
  | every helper from `scalar_inv` to `squeeze_to`, as one list | 313 to 426 |

  The erasure of each builder's value is the existing example's code, by `rfl`. Cost, with
  documentation: `Deco` 91 lines, `Cst` 109, `PCode` 211, `ToCst` 110, the printer 146, the
  proofs 252; a block costs 17 to 35. The five helpers and their call instances are in
  `Ir/Helpers.lean`, each defined once; the examples use them from there.

  What the bytes depend on is listed in `contract-improvements.md`, D4. Not yet covered:
  arguments padded for alignment (`ec_pairing`), a comment between `switch` and its first
  `case` (the quotient interpreter), the Solidity outside the assembly blocks. For the
  interpreter's several hundred lines a small term notation for `Cst` will pay off; for the
  helpers it does not.
- **Text to tree** (decisions 59, 75 and 88; proved, `gen_printedText`). The statement `PrintedText`
  (`Midfall/Spec/Text.lean`) ties the string
  `A.verifierSol` to the verified trees: a small reader takes the two assembly blocks out of the
  text, turns each into a list of tokens and replaces each constant by its value; the lists are the
  tokens of `A.headGuard` and `A.main`, written by a structural function `tokensOf`. The text around
  the blocks is the expected Solidity text, and the key contract carries `A.payload`. There is no
  parser. The reader and `tokensOf` are then trusted in place of the printer; that solc reads Yul
  text as they do stays trusted (§12.1), and is tested against solc's own syntax tree
  (`tools/solctokens.py`).
  Side conditions, checked by `gen`: comments without line breaks, identifiers that are not keywords
  and do not collide with a constant's name, every constant's name bound to the value written
  (`textOk`, `Midfall/Gen/Printable.lean`).
  **No other tree has these tokens** (decision 106; `gen_onlyTrees`,
  `Midfall/Proofs/Text/Unique.lean`): `tokensOf` is injective on trees that a text can say. So the
  text of a generated verifier, read by Yul's grammar, is the verified trees and nothing else. This
  holds of every text the reader accepts: if the Rust generator's file has the same tokens, it is
  the text of the same trees.
- **Fixpoints are a search with a checked result.** The two layout iterations run with the Rust
  bounds. `Plan.build` then checks that the layout it returns is self-consistent (recomputing the
  payload from it gives the same lengths and operand widths) and fails otherwise. Correctness
  uses the check. Only coverage needs the iteration to converge.

Every proof about `gen` starts from one record, extracted once from a successful run:

```lean
/-- What a successful run of the generator guarantees. Nothing else about `gen` is unfolded. -/
structure GenFacts (H : Hash) (I : GenInput) (A : Artifacts) : Prop where
  code       : ∃ plan, Plan.build H I = .ok plan ∧ A.code = plan.code ∧ A.layout = plan.layout
  checked    : ∃ R, checkL A.ctx none (Plan.entryState I) 0 A.code = .ok R
  consistent : A.layout.ConsistentWith A.payload          -- the fixpoint check
  main       : IsBlockOf A.ctx.F A.code A.main            -- definitions and code: §12.1
  text       : A.verifierSol = (Shell.wrap A.headGuard A.main).print

theorem gen_facts (h : gen H I = .ok A) : GenFacts H I A
```

`Plan.entryState I` is the scope `vk`, `shell_selector`, nothing known, every slot meaningful
except those that touch `[0x80, I.layoutBase)` (decision 38). For `raised` the code starts with
the guard (decision 40). The part of these facts that `memory_safe` needs is `MainChecked`
(§12.1).

### 9.1 Departures from the Rust layout

There are two. Neither changes the Rust generator.

**1. The Lagrange table pad. Always on; zero for every existing contract.**

```lean
def lagrangeTableWords (ni nneg : Nat) : Nat := ni + nneg + 1 + (if ni = 0 then 1 else 0)

/-- Words by which the slots after the PCS windows move up. Zero for every existing contract. -/
def lagrangePad (ni nneg : Nat) : Nat := (xNWord + lagrangeTableWords ni nneg) - qEvalCptrWord
```

With `xNWord = 26` and `qEvalCptrWord = 201` the pad is zero exactly when
`ni + nneg ≤ 174`. Above that the later slots move, and the output differs from the Rust output in
those addresses and in what the Rust generator derives from addresses: bytecode operand widths,
the key contract's length and code hash. The Rust output is the broken one there.

**2. The base of the low regions. A render option (§12.1; PLAN.md §3, decision 33).**

```lean
inductive LayoutMode | pin | raised

/-- Where the low regions start. -/
def lowBase : LayoutMode → Nat
  | .pin    => 0x80
  | .raised => 0x1000
```

**`raised` is the pinned layout with every low address moved up by the same amount**
(decision 39). At the pin not every low address is written from the base (register F17), so
the rule is stated per region:

| Low region | `pin` | `raised` |
| --- | --- | --- |
| transcript buffer, PCS pairing work area, return words | `0x80` | base |
| accumulator batch frame | `0x100` | base + `0x80` |
| final pairing frame | `0x300` | base + `0x280` |
| key contract's construction buffer | `0x80` | `0x80`: its assembly is not marked memory-safe |
| floor of the accumulator MSM work area | `0x7000` | `0x7000`: it is a floor, not a start |

Everything above the low regions follows: the key payload starts after the highest low region,
and every later region after it.

| | `pin` | `raised` |
| --- | --- | --- |
| Verifier text | equal to the Rust output | differs in addresses, in what is derived from them, and in the two guards |
| Key contract | equal to the Rust output | **differs**: the quotient bytecode holds memory addresses as operands |
| Derived from addresses | | bytecode operand widths (an address of `0x10000` or more takes a wider opcode), the key contract's length and code hash, the certificate hash |
| Tested against | the Rust output, byte for byte | nothing external: its correctness is the theorems. A test compares its shape with the `pin` output |

An earlier version of this section said the key contract is the same in both modes. That was
wrong: the generator inventory found the addresses inside the bytecode
(`vm/mod.rs:1579-1587`).

The plan takes the base as a parameter. Nothing else in the generator or the proofs
distinguishes the two modes, except the guard in front of the main block.

## 10. The algebra theorem

Stated on the meaning (`Meaning.run`), a function on words. Its proof introduces the typed view the lowering layer
deliberately lacks:

- `toFr : U256 → ZMod r`, and `decodeG1 : words → Option G₁` through the codec;
- a **good-path invariant**: `success = 1`, scalar slots canonical, point slots decodable.

The proof goes through one intermediate object, the **typed program**: the contract's algorithm,
in the contract's order and with its fused multi-scalar multiplication and its batched pairing,
but on field and group values, with `none` for rejection.

```lean
/-- The contract's algorithm on abstract values. Built from the same plan as the program. -/
def Typed.run (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (plan : Plan) (ms : List Msg) (inst : List (ZMod r)) : Option Unit

/-- Part 1. Word arithmetic is field arithmetic, and the precompiles are the group. Mechanical. -/
theorem words_refine_typed (hP : Eip2537.Holds E.g1 c₂ P.product) (hvk : Decodes E.g1 I vk params) :
    Meaning.Accepts A W P H call ↔
      ∃ ms inst, decodeCalldata … call.calldata = some (ms, inst) ∧ Typed.run E H plan ms inst = some ()

/-- Part 2. The contract's algorithm gives the Rust verifier's verdict. Mathematics only. -/
theorem typed_eq_reference (hx : ¬ Excluded E H F params vk ni acc call.calldata) :
    Typed.run E H plan ms inst = some () ↔
      verifyMsgs E H Features.solidity params vk inst ms = .ok () ∧ accumulatorOk E params vk cfg.accumulator inst
```

- Part 1 uses the precompile hypothesis and the garbage-path lemma, and no fact about PLONK.
- Part 2 uses the exclusions and no words, bytes or precompiles.
- A disagreement found in part 2 is a disagreement between two algorithms, which is the kind of
  bug the register is for.

The stages below apply to both parts.

| Stage | Claim | Exclusion that enters |
| --- | --- | --- |
| Garbage path | If the invariant breaks, or a reached call site is answered with a failure, the run ends in rejection | |
| Parsing | The call decodes exactly when the contract's read loops pass | |
| Transcript | Same absorbs and squeezes, so the same challenges | |
| Lagrange | Batch-inverted values equal the Reference's | challenge in the domain |
| Quotient | Fold invariant of §7.2 against the Reference's `y` fold | lookup denominator zero |
| Linearization | Same scalars and the same limb expansion | |
| Multi-open | One fused MSM equals the Reference's per-set MSMs | |
| Accumulator, pairing | Batched pairing equals the two separate checks | alpha collision |

Reused: the port's transcript theory, `calldata_roundtrip`, `Eip2537.Holds`, `modexpInv_correct`.

## 11. Coverage

`Supported I` is a predicate on the input alone. Its conjuncts come from the generator's own
failure sites:

- **Shape:** at least one advice column; exactly one committed and one public instance column; no
  rotated instance query; every advice column queried; no virtual selectors; lookup rotations 0 or
  1; no duplicated query.
- **Accumulator:** 7 limbs of 56 bits; offset and payload inside the instances; point pair has no
  tail; tail length is 0 or `1 + fixed + permutation`.
- **Sizes:** at most 28 distinct rotations; at most 65 commitments in a point set; at most 56
  evaluations over all sets; interpreter operand widths; selector index at most 255 and gap at
  most 65535; memory below `2^32`; at least two negative rotations.
- **Profile:** the v1 render options.

No bound on the instance count is needed, because of §9.1.

Hard parts:

- **The check accepts the generated code for every supported input.** This is the theorem that
  the layout is safe. It is proved with acceptance triples, one per family builder (§5.8), and
  composed by sequencing. It is the larger half of the coverage proof.
- **The two layout fixpoints** (limits 3 and 8 in Rust) converge.

`coverage` also gives the fact that `gen` succeeds on the deployed input, so the check never has
to be evaluated by the kernel on a whole contract (§5.10).

## 12. Shell and deployment

Drafted 2026-12-21 from the template, the deployed file and the vendored semantics
(`Shell.lean` and `Input.lean`, compiled, to be installed as `Spec/Shell.lean` and
`Spec/Input.lean`). solc 0.8.30 and 0.8.35 are now in `formal/.toolchain/solc`; §12.1 says what
was compared with their output.

**What the wrapper is.** Two public functions and nothing else: `verifyProof(bytes,uint256[])`
(selector `0x1e8e1e13`, `view`) and the getter of `address public immutable AUTHORIZED_VK`
(selector `0x42b72597`). No `receive`, no fallback, no events, no custom errors. `verifyProof`
has two assembly blocks, with `address vk = AUTHORIZED_VK;` between them; both are generator
output.

```lean
/-- The Yul the Solidity file means, as a function of the two assembly blocks. -/
def Shell.runtime (fmp : U256) (headGuard main : Block EVM.Op) : Block EVM.Op :=
  prologue fmp ++                                -- mstore(64, fmp): solc's `memoryguard(128)`
  [if iszero(lt(calldatasize(), 4)) {
     switch shr(224, calldataload(0))
     case 0x1e8e1e13 { callvalueCheck; abiDecodeVerifyProof; { headGuard };
                       let vk := loadimmutable("AUTHORIZED_VK"); { main }; returnFalse }
     case 0x42b72597 { callvalueCheck; …; return the immutable, masked to 160 bits }
     default {} }] ++ revert(0, 0)

structure Call where
  calldata : Bytes
  value    : U256

/-- The state a call starts in: the world's accounts and immutable; the call's calldata and
    value; the hash `H` for `keccak256` and `extcodehash`; memory zero, no return data. -/
def Shell.callState (W : ExecEnv) (H : Hash) (call : Call) : EvmState

structure Linked (A : Artifacts) (W : ExecEnv) : Prop where
  code   : W.extCodeOf (W.immutable "AUTHORIZED_VK") = 0xfe :: A.payload
  notOne : (W.immutable "AUTHORIZED_VK").toNat % 2 ^ 160 ≠ 1
```

| Piece | Source | Compared with solc output |
| --- | --- | --- |
| Two functions, the selectors, the two blocks, the immutable read | template, deployed file, Keccak recomputed | not needed |
| Prologue; dispatcher shape; ABI decoder of `(bytes, uint256[])` with its nine checks | the earlier project's model | read against solc 0.8.30 and 0.8.35 output for the Nightfall verifier: same |
| Non-payable check; the getter's decode check and 160-bit mask | knowledge of solc's code generator | read against the same output: same |
| `return false` after the main block | knowledge of solc's code generator | **no**: dead code, absent from the optimized output |

Points the statement needs that this section did not have before:

- **Call value.** `verifyProof` is not payable, so a call with value reverts. `Call` carries the
  value and the headline says so: accepts exactly when the value is 0 and the Reference accepts
  (PLAN.md §3, decision 30).
- **The getter.** It returns the key contract's address as one word. If that address were 1, a
  getter call would return the same bytes as `true`. `Linked.notOne` excludes it; address 1 is a
  precompile and holds no contract.
- **The code hash needs no hypothesis.** The vendored semantics computes `extcodehash` as the
  hash of the code, with the same `H` as `keccak256`. The generator prints
  `H(0xfe ‖ payload)`, so the contract's hash check passing is a lemma about `gen`.
- **The ABI decoder runs before the assembly.** `lowering` must show that the assembly's own
  exact-shape checks imply the decoder's nine checks.
- **A selector miss or calldata shorter than 4 bytes** reverts with no data.

### 12.1 What stays trusted about solc, and the memory-safe promise

Trusted: that solc's output for the wrapper behaves as `Shell.runtime`, and that solc compiles
the two assembly blocks as the Yul they contain.

**The second part has a condition.** The blocks are marked `memory-safe`. Solidity allows such a
block scratch memory below `0x40`, and memory at or after the free memory pointer's value when
the block starts. In return solc may keep stack variables in memory below that pointer, from
`0x80` upward. If the block writes there too, the compiled code need not behave as the source's
Yul (register F14).

The generator has two layouts (PLAN.md §3, decision 33):

| | `pin` | `raised` (default) |
| --- | --- | --- |
| Base of the low regions | `0x80` | `0x1000` |
| Output | byte-identical with the Rust generator at the pin | differs from `pin` in address constants and two guards |
| Is the promise kept? | only if solc reserves nothing; it reserved `[0x80, 0x8e0)` for the Nightfall verifier | yes: the guard reverts unless the free pointer is at or below the base |
| What covers the bytecode | a test per artifact and key, `formal/tools/spillcheck` | the assumption about solc, and `memory_safe` below |

**What the test for `pin` asks** (register F14; PLAN §3, decision 162). It runs solc's optimized
intermediate code, the constructor included, and reports every read by one side of a byte that the other
wrote. A statement that no run executed is not passed over. It is decided in two steps:

1. *Can it touch solc's memory?* The text gives an interval for each address it uses.
2. *Can it run at all with this key?* The code is run once more with everything that depends on the
   call unknown, and both ways are followed at each decision on an unknown value. What this run does
   not reach, no call reaches.

If neither excludes it, the answer is NOT CHECKED. Step 2 rests on the key contract being the one examined
(`Linked`) and on the tool's reading of Yul; it is an argument about a Python program, not a theorem.
For the Nightfall verifier of block size 8: no interference on the executed paths, and 7 statements that no
run executes cannot run with this key. Another key needs its own run.

The guard is the first statement of the main block, and of the constructor's self-test:

```yul
if gt(mload(0x40), TRANSCRIPT_MPTR) { revert(0, 0) }
```

The guard is ordinary checked code (decision 40) and the model's free pointer is the parameter
`fmp` (decision 43; §2.2). So the meaning of the generated code contains the guard: it rejects
every call when `fmp` is above the base (`guard_fails_closed`, §2.4), and `certified_generator`
assumes `fmp` at or below it for `raised`.

**`memory_safe`, proposed as a sixth statement (decisions 34 and 56).** In a linked deployment
the generated assembly neither reads nor writes memory in `[0x80, base)`:

```lean
/-- Started in a chain state where the verifier is linked to its key contract, a run leaves the
    bytes of `[0x80, base)` as they were. And two start states that differ only there end the
    same way: the same kind of halt, the same returned bytes. -/
theorem memory_safe (I : GenInput) (A : Artifacts) (h : gen H I = .ok A) :
    WindowUntouched (Linked A) 0x80 (layoutBase I) A.main
```

- solc needs the block to leave `[0x80, fmp)` alone. With `fmp` at or below the base, which
  `certified_generator` assumes for `raised`, this statement gives that. For `raised` and `fmp`
  above the base, the guard reverts having read only the pointer.
- For `pin` the window is empty and the statement says nothing.
- It is about runs in which no precompile call fails. `MemorySafeDespiteFailures` says it of the runs in
  which calls may fail (2026-12-23, decision 158).
- It follows from the check: every access of checked code is to a slot of the layout, and the
  layout's slots are outside the window.

**Proved for any checked code** (2026-12-21, `Proofs/Lowering/Window.lean`):

```lean
/-- Byte `a` lies inside some region of the layout. -/
def Layout.InFootprint (L : Layout) (a : Nat) : Prop :=
  ∃ r, (L.region r).base ≤ a ∧ a < (L.region r).base + 32 * (L.region r).words

/-- Memory outside the footprint is as it was. Soundness (§5.6) now concludes it for every run. -/
def MemKeep (L : Layout) (m m' : Nat → UInt8) : Prop := ∀ a, ¬ L.InFootprint a → m' a = m a

theorem windowUntouched_of_check (C : Ctx) (World : ExecEnv → Prop)
    (hW : ∀ W, World W → RomLinked C.L W)     -- the chain state holds the key's payload
    … (hb : IsBlockOf C.F p b) (hE : RomEntry C.L D)   -- no word of the key counts as loaded
    (h : checkL C none ⟨["vk", "shell_selector"], [], D, true, []⟩ 0 p = .ok R) …
    (hfp : ∀ a, lo ≤ a → a < hi → ¬ C.L.InFootprint a)                  -- no region in the window
    (hD : ∀ r i, D.has C.L r i = true → ivDisjoint (C.L.addr r i, 32) (lo, hi - lo) = true) :
    WindowUntouched World lo hi b

/-- What `gen` must establish about its output. -/
structure MainChecked (I : GenInput) (A : Artifacts) : Prop where
  block     : IsBlockOf A.ctx.F A.code A.main
  checked   : ∃ R, checkL A.ctx none
    ⟨["vk", "shell_selector"], [], A.ctx.L.entryD 0x80 I.layoutBase, true, []⟩ 0 A.code = .ok R
  sites     : ∃ n, sitesL A.code 0 = some n
  footprint : ∀ a, 0x80 ≤ a → a < I.layoutBase → ¬ A.ctx.L.InFootprint a
  rom       : ∀ ro, A.ctx.L.rom = some ro → ro.var = "vk" ∧ ro.bytes = A.payload

theorem memorySafe_of (h : ∀ H I A, gen H I = .ok A → MainChecked I A) : Statements.MemorySafe gen
```

**Why `Linked` is there** (PLAN.md §3, decision 56). With a read-only region the block's
behaviour depends on the code at the key's address:

- The block compares that code's size and hash with constants and then runs it as a program.
  The hash is a parameter of every statement, so equal hashes do not give equal code.
- A program other than the generated one may read any address below `2^16`, the window
  included. For an arbitrary chain state the statement would not be provable, and for an
  adversarial hash it would be false.
- `lowering` and `certified_generator` assume `Linked` too, so nothing they cover is lost. A
  call to a linked verifier starts in a chain state of the statement (`linked_callState`).

In the proof, `Linked` gives the invariant's clause "the variable `vk` holds the address of the
payload" (`RomVar`). The clause "loaded words hold the payload" is vacuous at the start: the
entry state `Layout.entryD` counts no word of the key's region as loaded, and the block loads
the key before it reads it. `Examples/Rom.lean` proves the property for a small block that loads
a key and switches on its first byte (`romCode_window`).

Three things separated it from `memory_safe` for the generator's output. All three are in the
tree since 2026-12-21 (`Ir/Code.lean`, `Proofs/Lowering/Block.lean`, `Window.lean`,
`Examples/Guard.lean`), and `memory_safe` is reduced to the five facts of `MainChecked`.

- **Helpers.** The main block is one Yul block that holds the definitions of the helper table
  and the erasure of the code. The definitions are not all at the start: the three quotient
  helpers are printed in the middle
  (`templates/partials/verifier/QuotientAndLinearization.yul:47-49`). So the shape is stated
  without fixing their place:

  ```lean
  /-- The printed definitions of a helper table, in table order. -/
  def emitFns (F : Fns) : List (Stmt EVM.Op) :=
    F.map fun p => .funDef p.1 p.2.params p.2.rets p.2.body

  /-- `b` is a main block for table `F` and code `p`: its top-level definitions are the
      table's, in table order; its other statements are the erasure of `p`, in order. -/
  structure IsBlockOf (F : Fns) (p : List ACode) (b : List (Stmt EVM.Op)) : Prop where
    defs : b.filter (fun s => !notFunDef s) = emitFns F
    code : b.filter notFunDef = emitL p

  theorem isBlockOf_append : IsBlockOf F p (emitFns F ++ emitL p)
  theorem isBlockOf_concat : IsBlockOf F₁ p₁ b₁ → IsBlockOf F₂ p₂ b₂ →
      IsBlockOf (F₁ ++ F₂) (p₁ ++ p₂) (b₁ ++ b₂)

  /-- In the scope the block hoists, its statements run exactly as the code does with the
      helpers in scope. -/
  theorem step_block (h : IsBlockOf F p b) :
      Step D (hoist D b :: funs) V st (.stmts b) (.sres Vb st' o) ↔
        Step D (scopeOf F :: funs) V st (.stmts (emitL p)) (.sres Vb st' o)

  /-- Soundness for the whole block, in any world; no hypothesis about functions in scope. -/
  theorem holds_block … (hb : IsBlockOf C.F p b) (h : checkL C none S 0 p = .ok R) …
      (hI : Inv C.L env S σ V st) :
      TT funs V st (.stmt (.block b)) (fun V' st' o =>
        ∃ Vb, V' = restore V Vb ∧ PostW W C.L env none S.ns.length … Vb st' o ∧
          MemKeep C.L st.memory st'.memory)
  ```

  Two facts of the Yul semantics carry it: a block hoists its definitions before it runs, and a
  definition met as a statement does nothing. `windowUntouched_of_check` then holds for every
  main block with no condition on the table. `lowering` uses `holds_block`.
- **The entry state of the check.** `hD` says that no slot the check holds meaningful at entry
  overlaps the window. The default entry state holds every slot meaningful, including indices
  past the end of a region, whose addresses can fall anywhere. So the generator starts the
  check from "every slot except those that touch the window" (decision 38), and with a
  read-only region also except the region's own slots (`Layout.entryD`, decision 56). Code that
  never reads the window, and loads the key before reading it, is accepted either way.
- **The guard is checked code** (decision 40). The layout gets a one-word region for the
  free-memory pointer at `0x40`, and the guard is the first statement of the code:
  `.ifNZ (.op2 .gt (.load (.lit 0x40) .fmp 0) (.lit 0x1000)) [.revert0]`. The check accepts it
  from the entry state above, rejects it if the pointer word is killed too, and its erasure is
  the guard of the statement file. So no theorem treats the guard specially, and the meaning
  of the generated code includes it.

What `memory_safe` then needs of `gen` is five facts about its output, each established by a
check `gen` runs or by how it builds the block: the main block is `IsBlockOf`; the check
accepts the code from the entry state above; the call sites are numbered in order; no region of
the layout meets the window; and the read-only region, if any, is the key the generator printed.

**The pinned layout was measured on the Nightfall verifier** with solc 0.8.35 and 0.8.30: 67
slots reserved, 66 used, no collision with the verifier's writes, because solc's variables are
all live between the transcript phase and the final frames (register F14 has the table and the
limits of the test).

**The model was read against solc's output** for the same file, both versions: the prologue, the
dispatcher, the nine checks of the ABI decoder, the value checks and the getter are the same
statements in the same order. The `return false` after the main block is dead code and solc's
optimized output does not contain it. A mechanical comparison is still to be built.

## 13. Proof discipline

### 13.1 Rules

1. A block proof file contains no Yul constructor and no Yul text. It refers to `Block.emit`.
2. Code is stepped by the tactic `wp_run`, never by hand-written chains of `have`.
3. A helper function is proved once and called through the summary table.
4. Loops use `Triple.forCount` or the interpreter rule. No ad hoc induction over `Step`.
5. Straight-line arithmetic goes through `FExpr` (§5.7).
6. One definition of "unchanged outside", `MemKeep` (§12.1). The baseline has five.
7. No `native_decide` and no `bv_decide` under the generic theorems, since both add axioms; no
   `sorry`; no axiom outside the allowed list. Word facts use `omega` and `bv_omega`.
8. The statement file changes only with your approval.

### 13.2 Measure

CI reports proof lines per emitted line, per block. Milestone M1 sets the budget.

### 13.3 When a proof does not close

1. Classify: proof gap, wrong meaning, port error, generator bug, contract bug.
2. Build a falsifier: a Lean `example` with concrete values, or a call replayed in revm.
3. Log it in the bug register with the evidence and a severity.
4. Then decide: fix the Lean side, add an approved exclusion, or narrow the supported class.

### 13.4 Documentation

Documentation is part of the deliverable. An undocumented theorem is not finished, and a comment
that claims more than the statement proves is a defect of the same rank as a `sorry`.

**Every file** opens with a module docstring (`/-! … -/`) with these headings:

| Heading | Content |
| --- | --- |
| Purpose | What the file is for, and which layer of §3 it belongs to |
| Main definitions | Each one in a line of plain words |
| Main statements | Each theorem in plain words, without Lean notation |
| Proof strategy | How the main proofs go: the induction, the invariant, the key lemmas |
| Assumptions | What is assumed or trusted here, or "none" |
| References | The SPEC section; the Rust file and lines, or the template, at the pin |

**Every declaration** has a docstring (`/-- … -/`): definitions, structures and each field,
inductive types and each constructor, theorems, non-trivial instances.

- It says what the thing means, not what its type is.
- A definition ported from Rust cites the Rust path and lines, and states any difference.
- A definition that implements a departure, or touches a bug-register entry, cites the entry.

**Every theorem a reviewer audits** has a docstring with, in this order:

1. The statement in plain words.
2. Each hypothesis and why it is needed; the counterexample without it, when one is known.
3. What the theorem does not say.
4. Where it is used.

These are the headline theorems, the soundness theorem of the check, every acceptance triple
and meaning lemma of a builder, every theorem
exported from a directory, and every named assumption. An auxiliary lemma (a step used inside one
file) has a docstring of one or two lines: what it says in plain words and where it is used. The
prototype showed that the four parts on small lemmas produce boilerplate that hides the ones that
matter.

**Every proof longer than a few lines** opens with a strategy comment:

- the plan as numbered steps, and step markers in the proof that match the numbers;
- for a loop, the invariant in words;
- for an induction, what is inducted on and what had to be generalised;
- the lemmas that carry the argument.

Comments explain why. They do not narrate what the next tactic does.

**Every block family** documents, next to the code:

- the Yul it emits for a small example, and the template it reproduces;
- a table of the slots read, written and used as scratch, and the meaning in ordinary
  mathematical notation;
- the loop invariant if any, and why the footprint is what it is.

**The statement file** is written as a reading guide. Each headline theorem's docstring defines or
links every symbol, lists what is assumed and what is excluded, says what a reviewer should check,
and gives one worked instance.

**Each named assumption** says what in the real world it stands for, cites its source (for a
precompile, the EIP and section), and says what would break if it were false.

**Each directory** has a `README.md` with a map of its files and a reading order.

Enforcement:

- `linter.missingDocs` is on for the whole project, and warnings fail CI.
- A script fails CI when a file lacks the module docstring or one of its headings.
- A change to a statement updates its docstring in the same change. Review compares the two.
- The API documentation is built as HTML in CI, so the work can be read without an editor.

### 13.5 Testing before proving

A wrong meaning or a wrong signature should be found in seconds by a test, not after days in a
proof. Tests never stand in for a proof and no theorem cites one.

| Test | What runs | What it catches |
| --- | --- | --- |
| Block execution | The block's emitted code in the Yul interpreter (`Interp.run`, adequate for the relation), from generated stores, with toy precompile and hash functions; compared with the block's meaning | A meaning that does not match the code. Valid because the lowering theorem is for every precompile function and hash |
| Replay | `Meaning.run` on a corpus call, with the precompile and Keccak answers recorded from the same call in revm as its tables; the verdict and chosen slots compared with revm and with the Rust trace | A wrong meaning on real data, without implementing the curve in Lean |
| Replay with the curve (2026-12-22) | The port and `Meaning.run` on calls with an accumulator, with precompiles that compute, pairing included (`test/accumulator/`); the verdicts compared with the pinned Rust verifier and with the compiled contract in revm | A port that is not Rust, on the part that the traces do not reach; a wrong meaning on real data |
| Static footprint | The literal addresses a block's code can write, collected from its syntax, compared with its signature | A signature that forgets a write, which is how the Lagrange overlap went unseen in Rust |
| Mutation | Each rejecting call of the corpus through the replay | A meaning that accepts too much |

A failing test is handled like a proof that does not close (§13.3): classify, then log.

## 14. Modules

The file tree, the import layers, the generator's call tree, the theorem tree and the size budget
are in [PLAN.md](PLAN.md) §5. Two points of it change what earlier sections say:

- **Constructs** (called kernels in ADR 0007 and in the prototype logs of §18). Lowering is
  proved per construct, not per block family (ADR 0007, approved on 2026-12-21). The
  constructs are the constructors of one annotated code type, with one check and one
  soundness theorem (§18.3). A family is a builder with no lowering proof. Since milestone M2
  the quotient interpreter is ordinary checked code too (§7.1), and the table for hand-proved
  blocks is removed.
- **Two places per family**, not three files: `Ir/Blocks/<Family>.lean` builds the IR value, and
  `Proofs/Lowering/Blocks/<Family>.lean` exists only if the family needs a lemma.

## 15. What is reused from `formal/baseline`

| Piece | State found | Decision |
| --- | --- | --- |
| Vendored `yul-semantics` at `c9914c1` | two built-ins added | reuse |
| `Bridge`: dialect, determinism | proved; 3 `sorry` on Keccak invariance and world locality | reuse; drop or prove the three |
| `Wp`, `WpX`, `WpBridge`: `wp_sound`, `wp_exists`, `Bfun` | proved | reuse |
| `LoopRule` | proved, all-runs only | reuse; add the existence twin |
| `WpTac`: `wp_run` | works with an empty summary table | reuse; populate the table |
| `Word`: `loadWord_storeWord_same/disjoint` | proved | reuse |
| `scalarInv_call_contract` | proved, says nothing about memory | restate with a frame |
| Batch inversion | postcondition only; loop not proved | prove fresh |
| `ShellModel` | proved, for the baseline contract | adapt |
| `Assumptions/*` | `Eip2537.Holds`, codec laws, two-adicity | reuse |
| Port `Halo2/Exec` (16k lines) | truncation yes; trailing bytes rejected; Rust `Accumulator::check` ported, its use not | copied; audit in Phase 2 |
| `calldata_roundtrip` | proved, but its two layout hypotheses lost their proofs when the old generator was cut | reuse; reprove the hypotheses for the new layout |
| Quotient reference VM | untyped byte list | replace with `QInstr` |
| Lowering V1 to V3, text port, `Compiler/` | unfinished or per-output | not reused |

**State of the copy (2026-12-21).** The port is in `formal/Midfall/Reference` (37 files, about
22,400 lines) and `formal/Midfall/Spec` (12 files, about 7,000 lines, with the shell and verdict
models written since). It builds from nothing in
43 s without compiling any dependency. The conformance runner agrees with Rust on both replay
bundles (327 values each). Details and every signature: `reference-port-inventory.md`.

- No `axiom`, `native_decide`, `unsafe` or `opaque` in it. The one `sorry` was a placeholder
  definition for a soundness statement that nothing used; the file is removed.
- Left out: `Assumptions/CurvePairing.lean` (five axioms, unused by the port).
- Cut: the calldata codec's dependence on the old generator, replaced by 38 copied declarations.
- **Documentation:** done in two passes on 2026-12-21, each checked by comparing every
  declaration before and after (kind, type, value): none changed. Every file opens with the
  six-heading module docstring of §13.4; about 350 docstrings and 180 strategy comments were
  added; `Reference/README.md` gives the map. A few known-answer definitions and structure
  fields are still without a docstring. Module paths and namespaces still disagree
  (`Midfall.Reference.Exec.Native` declares `Midfall.Halo2`).
- **Known-answer checks gate the build:** the 122 Boolean checks are `#guard` commands. Before
  2026-12-21 they only printed.
- **`Eip2537.Holds` covers** G1 addition, a one-pair MSM and a two-pair pairing. The contract
  also calls the MSM precompile with many pairs (78 in the Nightfall contract). The precompile
  model computes a many-pair MSM as a fold, so the many-pair fact is a lemma to prove from the
  existing clauses, not a new assumption.

## 16. Other projects: contrast and what we take

Where the facts come from:

- §16.1 to §16.6 rest on the survey of 2026-12-21, which read each project's proof sources from
  shallow clones. File names and line counts are the survey's; the repositories were not opened
  again for this document. The survey did not read Verity's lower-layer proofs, so claims about
  them are marked.
- §16.7 covers projects outside the survey, from their papers and project pages. Their sources
  were not read.

No formal verification of a generator of SNARK verifiers was found.

### 16.1 Side by side

| | Proved for | Memory in the proofs | Unit of proof | Failure | Direction | Left trusted or assumed |
| --- | --- | --- | --- | --- | --- | --- |
| Nethermind, ZKsync verifier (EasyCrypt) | one contract, one key | byte map; memory after a function written as a chain of stores | Yul function, 4 to 6 levels each | a `reverted` flag that does not stop execution | both, for inputs on the curve | one axiom per key point; hash axioms on buffer bytes; 20+ curve axioms; `gas()` is 42 |
| EquiVM (Lean 4) | one contract's bytecode | a concrete byte-array term | opcode, then generated basic-block summaries | terminal cases; out-of-gas is an escape | refinement, with the escape | `native_decide`, 2,943 uses |
| fiat-crypto (Coq) | every prime its checks accept | none: the programs are pure | compiler pass, for all programs | `Success` as a hypothesis | equality of functions | the printers to C, Rust, Go |
| powdr Yul compiler (Lean 4) | every Yul program it accepts | `Nat → UInt8`, matched pointwise | Yul construct, one induction | halt outcome | forward only | a hypothesis that external calls are realised |
| Verity (Lean 4) | contracts written in its language | not confirmed | not confirmed | a result relation | not confirmed | agreement of its IR with Yul is a hypothesis of the top theorem |
| Rupicola (Coq) | one program at a time, by lemma search | separation logic | source construct | predicate on the continuation | forward | Bedrock2's compiler below it is proved separately |
| **This design** | every supported key | named word slots and a live set | block family, 3 levels | the meaning decides | both, exact | shell model, port fidelity, the precompile hypothesis, the Keccak link |

What is specific to us and absent from all of them: the output is fixed in advance, byte for
byte, by another program. We cannot choose code that is easy to prove.

### 16.2 Nethermind's proof of the ZKsync verifier

The closest in subject: a PLONK verifier in Yul, proved in EasyCrypt against a field-level
specification.

**What it does.**

- 70,362 lines of specification and proof for 1,710 lines of Yul, about 41 to 1. No `admit`.
- Per Yul function: the extracted code, a hand-cleaned copy (`low`), integer arithmetic with no
  memory (`mid`), and field and curve values (`high`), with extra levels where a step is too big.
- The step from memory to integers is 70 to 90% of every file. The step from integers to field
  algebra is 100 to 300 lines per function.
- The transcript initialisation alone takes about 26,000 lines, because memory is a byte map.

**How this design differs.**

| Topic | ZKsync proof | Here |
| --- | --- | --- |
| Keys | one, entered as an axiom per point | all supported keys; points are data |
| Memory after a block | an explicit chain of up to 15 stores, with lemmas to renormalise it | values of named slots, and a set of bytes left unchanged |
| Hash | axioms about the bytes in the buffer | a function applied to `readBytes` of a region |
| Revert | a flag; every later procedure needs a propagation lemma | the semantics halts |
| Verdict in a lemma | a disjunction pairing "reverted" with the spec's `None` | a `match` on the meaning; same content, one shape |
| Proof effort | written by hand per function | one lemma per block family, for all keys |

**Taken.**

- The three levels, and the observation that the top one is cheap.
- Inputs stated as "this argument is the word loaded from that fixed slot".
- A top theorem that case-splits on whether the inputs decode.

**New to adopt.**

- **An "encapsulated" level.** Their `high_encapsulated` is the high-level algorithm still in the
  shape of the code. We add the same thing: the typed program of §10. It separates "word
  arithmetic is field arithmetic", which is mechanical, from "the contract's algorithm is the
  Rust verifier's", which is mathematics.
- **Their one mathematical axiom becomes a hypothesis.** `axiom lagrange` says `x^N ≠ 1` implies
  `x` is not a power of `omega`. Here it must follow from a stated property of the key's domain
  (§2.6).

**Avoided.** Store chains, per-key axioms, hash axioms on memory contents, a constant for
`gas()`.

### 16.3 fiat-crypto

The closest in kind: a generator proved once for every parameter.

**What it does.** A generic algorithm is proved against its specification for all parameters, then
turned into a syntax tree with the parameters still universally quantified. Each compiler pass is
proved to preserve the tree's meaning. The per-prime theorem is an instantiation, under the
hypothesis that the pipeline returned `Success`.

**How this design differs.**

- Their programs are pure functions on integers. There is no memory, so nothing like our lowering
  theorem exists there.
- Their printers are trusted. Ours is proved against a small trusted reader of tokens
  (`gen_printedText`; PLAN.md §3, decisions 59, 75 and 88).
- They have no coverage theorem. Whether a prime is accepted is found by running the pipeline.
- They choose their output. We reproduce someone else's.

**Taken.** The overall shape: `gen I = ok A` as a hypothesis, checks as booleans, per-key results
by instantiation.

**New to adopt.**

- **One record of facts from success.** Their `use_curve_good` turns the boolean checks into
  propositions once. We add `GenFacts` (§9), so every proof starts from the same record.
- **One theorem per rewrite.** Their passes all have the shape "meaning preserved, well-formedness
  preserved". Each compound instruction of the quotient interpreter gets a theorem in that shape
  (§7.1).

### 16.4 powdr: Yul semantics and compiler

We build on its semantics (ADR 0005). The contrast is with its compiler proof.

**How this design differs.**

- `compile_correct` is a forward simulation from a source run. It proves nothing if the Yul
  program has no run, and determinism is proved only for the closed dialect where calls are stuck.
  We need "accepts if and only if", so precompiles are functions and a run is shown to exist.
- It goes from Yul down to bytecode. We stop at the `.sol` text (ADR 0003).
- It rejects `gas()`, which our contract uses at every precompile call (register C1), so it cannot
  extend our result downward today.

**Taken.** The semantics, the hash as an oracle field, external calls as a relation, rejection by
`none` for what cannot be verified.

**New to adopt.**

- **Test by execution before proving.** The interpreter `Interp.run` is proved adequate for the
  relation. Because the lowering theorem holds for every precompile function and every hash, a
  block can be executed in Lean with toy ones and compared with its meaning (§13.5).
- **Replay of real proofs.** The same idea with recorded tables in place of toy functions (§13.5).
- **Determinism.** With functional precompiles the dialect is deterministic, so one half of
  `Triple` follows from the other (§4).

### 16.5 EquiVM

**What it does.** Refinement of one contract's bytecode against a specification, with about
401,000 lines of Lean that are almost all specific to that contract: generated summaries per
basic block, chained by hand or by agents.

**How this design differs.** Everything there is per artifact, which is the opposite of a
generator theorem. It works on bytecode and tracks gas exactly. It leans on `native_decide`.

**Taken.** A library of reusable step lemmas; word-level load and store lemmas; a loop combinator
with an invariant.

**New to adopt.**

- **Say what gas does to the statement.** Their central predicate carries "or out of gas" in
  every lemma. Ours has no gas, so the headline must say what that means on chain (§2.4), and one
  more theorem is needed to make the on-chain reading sound (`failure_monotone`).
- **Classify the endings.** Their result relation distinguishes success, revert, invalid halt and
  more. Block contracts here state the exact ending of a rejection (§5.3).
- **Mechanical summaries.** They generate block summaries from the bytecode. We generate nothing
  per artifact, but the same analysis serves as a test: compute the bytes a block's code can
  write and compare with its declared signature (§13.5).

**Avoided.** `native_decide`, memory as concrete terms, anything per artifact.

### 16.6 Verity and Rupicola

**Verity.** Its end-to-end theorem takes the agreement between its IR and the Yul it emits as a
hypothesis. Whether that is discharged for all generated programs is not confirmed. In our terms,
that hypothesis is the lowering theorem, and it is the part we prove.

- **New to adopt:** its result relation compares storage and events as well as the return value,
  and its fragments must satisfy syntactic closure predicates. We take both as one idea: a
  syntactic predicate on emitted code (no `sstore`, no logs, no call other than `staticcall`)
  with one theorem that such code changes no storage and emits nothing (§5.3).

**Rupicola.** Compilation is proof search: a database of lemmas, one per source construct, and
the derivation is the compiler.

- **Not applicable as a whole:** a search cannot be told to produce given bytes.
- **Taken:** one lemma per construct; the frame is quantified, never written out; lemmas take
  the rest of the program as a continuation, which is the form our loop rule and sequencing use.
- **Considered and not taken: separation logic.** Their frame is a separating conjunction. Our
  layout reuses bytes by lifetime in at least five places, so ownership would have to be split
  and rejoined at each phase change. A live set and a computed disjointness check (§5.5) do the
  same job with no proof steps, and the semantics we build on has no separation logic.

### 16.7 Outside the survey

From papers and project pages only.

| Project | Relevant idea | Use here |
| --- | --- | --- |
| CompCert (Coq) | Forward simulation plus a deterministic target gives the converse. Untrusted heuristics are followed by a verified checker of their result | Determinism (§4). The two layout fixpoints run as a bounded search whose result is checked (§9). Difference: CompCert does not prove its checkers always pass; our coverage theorem does |
| Vale (F*) | A verification-condition generator that is itself verified and runs inside the checker, so stepping through code is computation and not tactic work | The WP functions and the reflection of §5.7 are the same idea; rule 2 of §13.1 keeps it that way |
| Clear (Nethermind, Lean 4) | Extracts a contract's Yul into Lean with a condition generator; the user writes an abstract specification per function | Per contract; archived by its owner on 9 September 2026. Its per-function abstraction is our helper summary |
| Lean's `bv_decide` | Decides bit-vector goals with a SAT certificate, at the price of an extra axiom per proof | Excluded with `native_decide` (§13.1). 256-bit word facts use `omega` and `bv_omega` |

### 16.8 What this pass changed

| # | Idea | From | Lands in | State |
| --- | --- | --- | --- | --- |
| 1 | Typed program between the word meaning and the Reference | ZKsync `high_encapsulated` | §3, §10 | adopted |
| 2 | Domain property stated, not an axiom | ZKsync `axiom lagrange` | §2.6 | adopted, then strengthened: `gen` checks it (decision 37) |
| 3 | `GenFacts`, one record from a successful run | fiat-crypto | §9 | adopted |
| 4 | One theorem per compound instruction | fiat-crypto passes | §7.1 | adopted |
| 5 | Execute blocks against their meaning before proving | powdr interpreter | §13.5 | adopted |
| 6 | Replay real proofs with recorded precompile and hash tables | powdr oracle design | §13.5, plan Phase 1 | adopted |
| 7 | One half of `Triple` from determinism | powdr, CompCert | §4 | prototype decides |
| 8 | Gas stated in the headline, and `failure_monotone` | EquiVM | §2.4, §3.3 | adopted, approved 2026-12-21 |
| 9 | Exact ending of a rejection in block contracts | EquiVM | §5.3 | adopted |
| 10 | Static footprint check against the signature | EquiVM | §13.5 | adopted as a test |
| 11 | No side effects, from a syntactic predicate | Verity | §5.3 | prototype decides |
| 12 | Fixpoints as search plus a checked result | CompCert | §9 | adopted |
| 13 | `bv_decide` excluded | EquiVM's axiom count | §13.1 | adopted |

Considered and not taken: store chains, per-key axioms, per-artifact proofs, compilation by proof
search, separation logic, proving below the Yul text.

### 16.9 The interpreter design against published work (2026-12-21)

A second pass, on decision 47 (§7.1) alone. The full report with every source and how it was
read is `comparison-decision47.md`. Two of its claims that postdate the first pass were
re-fetched: Clear's archival date, and the survey's title and authors.

| Question | Closest precedent | What it shows | Our choice |
| --- | --- | --- | --- |
| Following an interpreter over a known program inside a checker | Serval (SOSP 2019): an interpreter run symbolically becomes a verifier once the program counter is forced concrete before every fetch (`split-pc`) | Established practice. With a symbolic program counter their proofs diverge or time out | supported. Our program counter is concrete by construction |
| The same, for every program | Jitterbug (OSDI 2020): prologue, per-instruction and epilogue obligations, and one metatheorem proved in Lean | The "for every program" part is an induction that must be written; decision 47 removes the Yul proof, not this | supported, with this caveat |
| Read-only memory known to a verified analysis | CompCert's value analysis: read-only globals with a definitive initialiser; invariant `romatch` | Aliasing is excluded there by memory permissions. Their historical bug was the *source* of the content under separate compilation | supported, with a caveat: the EVM has no permissions, so every write must have a static range that the check can kill by |
| A generator that runs validators and may fail | Leroy (CACM 2009, §2.2): a compiler is verified if `Comp(S) = OK(C)` implies correctness; unverified code followed by a verified validator is a verified compiler; "certifying" means emitting a certificate for the client to check | Our generator is verified in this sense and not certifying | supported. `coverage` goes beyond the definition, which leaves success to testing |
| Verified on-chain proof verifiers | The ZKsync verifier proof (§16.2): one contract, in EasyCrypt | No verified *generator* of verifiers and no verified verifier with an embedded interpreter was found | no precedent |
| Small machines verified for all programs | Isabelle's HOL-IMP compiler; Jitterbug; CertrBPF | Common shape: a decidable well-formedness test, an invariant indexed by the program counter, one lemma per instruction, one composition lemma | supported: `Qvm.wf` and a static state per instruction |

Nothing found contradicts the decision. The limits others met (symbolic program counters, bounded
unrolling, condition generators normalised in the kernel) do not apply to a concrete program
followed by a check that is proved once.

**Taken** (numbering continues §16.8):

| # | Idea | From | Lands in | State |
| --- | --- | --- | --- | --- |
| 14 | `interp_accepts` as a generic theorem: an abstract machine state, a static state that is a function of it, one obligation per arm, one induction over the program; `Qvm.wf` is the fold of the per-step test | Jitterbug | §7.1 | sent to the M2 prototype |
| 15 | One lemma per memory-writing construct saying it keeps the read-only words | CompCert `romatch_store`, `ec_readonly` | §5.6 | sent to the M2 prototype |
| 16 | The read-only content lists only bytes the load writes; a read near the end must not need bytes past them | CompCert's definitive initialisers | §7.1 | open: the prototype tests it |
| 17 | A test that flips one program byte and expects the check to reject | Serval's named failures | §13.5 | sent to the M2 prototype |
| 18 | A test that Rust's offline stack check and `Qvm.wf` agree on real and mutated programs | CertrBPF | §13.5 | planned with the fixtures |
| 19 | The compiler from expressions to bytecode proved with `run_append` and "the compiled code leaves the value on the stack" | HOL-IMP | §7.1, algebra side | planned |

**Not taken:** the interpreter as trusted specification (Serval); bounded unrolling (hevm,
Kontrol); running the check in the kernel for one key (Vale's normalisation; §5.10 measured it
infeasible); permissions in the memory model; the hand proof of the loop.

**Risks the comparison adds,** each with a test in the prototype or a check on a statement:

- **Reads near the end of the payload.** `mload(q_pc)` on one of the last 31 program bytes reads
  past what the load wrote, unless the payload continues for 31 bytes after the program. Read
  in the Rust generator (`src/lowering/vk.rs:147-158`, `:186-195`): the payload is the header
  words, the quotient constants, the program padded to whole words, then the fixed and
  permutation commitments. So the condition holds for every key with at least one commitment,
  and it becomes a clause of `Qvm.wf`. The prototype confirms or corrects this reading.
- **A write whose range is not static** would break the read-only clause silently.
- **`Linked` must fix the length of the code,** since `extcodecopy` pads with zeros. It does:
  it is an equality of byte lists (§2.6; `Spec/Shell.lean`, `Linked.code`).
- **A branch on a run-time value inside a native arm** could leave a register unknown to the
  check; the arms are to be inventoried.
- **Cost of the compiled check:** each iteration's erasure is compared with the whole `switch`.
  It is a test, not a proof step; to be timed on the Nightfall program.

### 16.10 Third pass: the design after M1 and M2 (2026-12-22)

Where the design stands against the same projects, now that the two risky pieces are measured,
and what this pass takes.

| Topic | What others do | Where we stand | This pass |
| --- | --- | --- | --- |
| Proof size per line of Yul | ZKsync proof: 41 to 1; EquiVM: about 401,000 lines for one contract | 4 to 13 on the slice; 5 to 12 on the interpreter's arms; meaning 1 to 3 | targets are guides (user) |
| What a checker's acceptance is worth | CompCert: a verified validator after untrusted code is a verified compiler; Serval: an interpreter run on a known program is a verifier | soundness of `checkL` proved once; used for the interpreter | **taken further: the whole contract is checked first (M3, decision 53)** |
| Optimising passes | CompCert, CakeML, fiat-crypto: many small passes, one preservation proof each; fiat-crypto: one theorem per rewrite | planned as one theorem per compound instruction (idea 4) | **the compiler is ported as small passes over a normal form (ADR 0008)** |
| Proof or validation for a compiler's heuristics | CompCert validates register allocation; fiat-crypto has no coverage theorem at all | choice functions are data and cannot affect meaning; layout fixpoints are searched then checked (idea 12) | **the arithmetic compiler is proved, not validated (user; ADR 0008)** |
| Testing before proving | powdr: an interpreter proved adequate; CertrBPF, CompCert: differential tests against the original | blocks run in the Lean interpreter; two reference replays | **differential tests against the Rust generator, toolchain installed (decision 54)** |
| Per-instance theorem | fiat-crypto: per prime by kernel computation; ZKsync: one key as axioms | generic theorems; the per-key check is never evaluated in the kernel (§5.10) | unchanged: the deployed instance is closed by running the compiled generator |
| Below the source text | powdr: Yul to bytecode, without `gas()`; EquiVM: bytecode | stop at the `.sol` text (ADR 0003); solc's memory use measured, a gate per deployment | unchanged |
| Memory reasoning | separation logic (Rupicola); store chains (ZKsync); concrete byte arrays (EquiVM) | named slots, a live set, a computed disjointness check; a read-only region | unchanged |

**Taken in this pass** (numbering continues §16.9):

| # | Idea | From | Lands in | State |
| --- | --- | --- | --- | --- |
| 20 | Check the whole artifact before proving its parts: acceptance by a proved checker already carries memory safety and the lowering theorem for that instance | CompCert's validators, Serval | PLAN.md §3, decision 53 (M3) | adopted, chosen by the user |
| 21 | A compiler as small passes over a normal form, one proof per pass, one per fusion | CompCert, CakeML, fiat-crypto | ADR 0008; Phase 5 | adopted, chosen by the user |
| 22 | Differential testing against the original generator on many inputs | CertrBPF, CompCert | PLAN.md §3, decision 54 | adopted; toolchain installed with the user's permission |
| 23 | A committed baseline and one worktree per package, so independent packages are proved in parallel | ordinary practice of the large proofs surveyed | PLAN.md §3, decision 53 | adopted, chosen by the user |

**Offered and declined:** validating the arithmetic compiler's output by a proved polynomial
comparison (CompCert's translation validation applied to the whole compiler). It would have
removed the compiler proof at the price of `Coverage` for that part (ADR 0008).

## 17. Open points

1. **Point-pair identity.** The contract rejects an accumulator point that decodes to the
   identity. The Rust `Accumulator::check` accepts a pair of identities. Either the Reference
   decoder for the point-pair layout rejects identities, as the circuit does and as the Rust tests
   say is intended, or this is a fourth exclusion. Decided 2026-12-21, on my judgement (PLAN.md
   §3, decision 7): the decoder rejects them. Open to your veto.
2. **Subgroup checks.** The argument that every caller point is checked relies on `0x0c` checking
   terms with a zero scalar. That is in the EIP; `Eip2537.Holds` must state it.
3. **Extent of the domain exclusion.** The one place where Rust inverts `x^n - 1` with `unwrap`
   is under the trace feature, so the exclusion stands. What Rust then does is for the Lagrange
   stage to establish.
4. **Fixpoint convergence** for all supported keys is not known to hold.
   The printer's round trip stays a theorem and the test against solc is added as a cross-check
   (PLAN.md §3, decision 6).
5. **Internal check.** The check inside `gen` is acceptable only with coverage proved.
6. **Form of `failure_monotone`: settled.** The stronger form of §2.2 and §2.4, in which calls
   may fail independently, was confirmed on 2026-12-21. The extra rule of §3.3 is untested until
   the prototype's second round.
7. **Speed of execution in Lean.** Memory is a function from addresses to bytes, so the
   interpreter slows down as stores accumulate. Whether whole-program replay is practical, or
   needs a map-backed store proved equal to the function, is to be measured. For the meaning of a
   whole contract it is practical: an accepted call takes seconds, most of them in the curve's
   arithmetic (2026-12-22, `test/accumulator/`).
8. **`Reference.Accepts` restated** without a calldata layout (§2.3). Open to your veto.
9. **The native-to-messages theorem now holds for every hash** (`verify_iff_msgs`,
   `acceptsProof_iff`; done 2026-12-21). Closed.
11. **The verifier's read schedule equals the generator's proof layout.** Closed (2026-12-22): proved
   in `Midfall/Proofs/Algebra/Schedule/`. Its layout-free parts are stated in
   `Spec/Exclusions.lean`: `ReadKindsDetermined`, `ReadKindsPrefix`,
   `PrefixRunDetermined`. The first two are the port's width walk (`PresWidths`) strengthened
   from "every width is allowed" to "the sequence of widths is fixed"; the third is a new walk
   over the read primitives.
10. **Reading the accumulator from the public inputs** is defined and compiled (§2.3), with the
   round trips against both encoders. Left: the port's own stale accumulator model (Phase 2),
   and that the fixed-base names are distinct and in Rust's order (stated, not proved).
12. **A coordinate with two well-formed encodings.** The circuit normalises coordinate limbs to
   well-formed, not canonical, form (`field_chip.rs:1438-1448`), and the contract accepts only
   the canonical one. If a circuit can expose the other form, the contract rejects a proof the
   circuit accepts. That would be a completeness gap, outside the theorem, and is not settled.
13. **No rendered contract has the point-and-scalar layout with a tail.** Only the template was
   read for that loop. A corpus item is needed (the IVC example).
14. **The check accepts for every key.** Closed for two real loops (§5.8, §18.5): proved for
   every count with triples. Open: the frame lemma that brings a loop from about 200 lines to
   about 60, and the triples of the other families.
15. **Facts about the meaning without unrolling.** Closed (§5.9, §18.5).
16. **Kernel evaluation of the check on a whole contract.** Measured (§5.10): linear in time,
   but 10 GB or more of memory at 20,000 executed statements. Not on the proof path.
17. **The port against the Rust.** Both passes done (§2.3, `port-audit.md`). Open: the
   corrections in the port (PLAN.md, Phase 2).
18. **The two prototypes of round 4 are separate trees.** Monotonicity (4b) was proved for the
   check without calls and flags (4a). The merged check is written in Phase 3; the order on
   states must then include the two flag fields.

## 18. Prototype

The prototype folders named below were removed from the tree after commit a268dc8e (PLAN §3,
decision 118). `git show a268dc8e:formal/<path>` reads one of their files, and
`tools/prototype-files.txt` lists them.

A toy that exercises every layer once, before the real scaffold:

- three block families: straight-line arithmetic through `FExpr`; a range-checked calldata read
  that can revert; a counted loop over a region;
- `Layout`, `Store`, `Rep`, `Holds`, the generic frame lemma, and `Prog.wf` with `Prog.holds`,
  including a program in which a later block overwrites a slot;
- `Triple` from `wp_sound` and `wp_exists`, with precompiles and gas as functions;
- a toy `gen` with its lowering theorem in both directions and a coverage theorem;
- a printer whose output for one block equals the corresponding template text;
- if time allows, one block executed in the interpreter against its meaning (§13.5), which also
  shows that its contract lemma has a concrete instance.

It must build with no `sorry` and no axiom beyond the standard three.

### 18.1 Round 1: what was shown (2026-12-21)

`formal/prototype`, 6,027 lines, Lean 4.35.0 without mathlib. Rebuilt from deleted build outputs
in 28 s; no `sorry`, `axiom` or `native_decide`; every headline theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`.

| Claim of this document | Result |
| --- | --- |
| `Triple` from one `wp` proof gives both directions (§4) | Holds, for code without call summaries |
| `Rep`, `Holds`, the generic frame lemma, sequencing with an overwritten slot (§5) | Hold. An overlapping layout is rejected by the check with a named error |
| A loop with a symbolic bound, exact rejection (§5.3) | Holds |
| Toy `gen` with a two-way lowering theorem and coverage (§9, §11) | Holds, but the toy theorem speaks of the run's outcome only, not of the returned word |
| Printer output equals template text (§12) | Holds for one block, checked by `decide` |
| A block executed in the interpreter agrees with its meaning (§13.5) | Holds, by kernel evaluation in about 1 s |
| Determinism gives "every run" from "one run" (§4) | Holds: `Triple.of_exists` |
| `Straight` kernel (ADR 0007) | Holds. Two of the three hand proofs (139 lines) became instances of about 10 lines |
| `Loop` kernel (ADR 0007) | Holds with restrictions: empty `init` and `post`, per-iteration static states supplied by hand, about 100 lines per loop |

What had to differ from this document:

- **Variables.** `Rep` fixes the list of long-lived Yul variables, because the stepping tactic
  needs a concrete list. The kernels carry the scope as static data instead, which is the form to
  keep (§18.3).
- **Value lemma.** The expression lemma of §5.7 holds for every fuel above a bound and is anchored
  at a start state "up to memory, environment and halting". The simpler form did not compose.
- **Loop rule.** The loop rule of §4 takes one iteration as a `wp` goal. Kernels produce `Triple`s,
  so a second rule with a `Triple` body was needed (`Triple.loop`, about 100 lines).
- **Block contracts** carry required and guaranteed values of variables (`pre`, `post`). With the
  scope as static data these become the known values of §18.3.
- **Cost of the documentation standard:** 1,565 comment lines for 3,811 lines of code and proof,
  about a quarter to a third more text. See the adjustment in §13.4.

### 18.1a Round 2: precompile calls and failure monotonicity (2026-12-21)

`formal/prototype-call`, 2,272 new lines. Rebuilt from deleted build outputs in 14 s; no `sorry`,
`axiom` or `native_decide`; standard axioms only.

| Claim of this document | Result |
| --- | --- |
| `mayFail` as written in §2.2, with `gas()` reporting any word | Usable verbatim |
| A call site with a contract in both directions, deferred-failure pattern (§5.4) | Holds: `call_holds` |
| The same for the pattern that reverts at once | Holds: `callRevert_holds` |
| An all-runs rule under `mayFail`, with a choice of failing sites (§3.3 step 2) | Holds: `call_holdsMF`, by the same stepping tactic with three cases |
| Call-free code runs the same in every world, by one lemma on the syntax | Holds: `lift`, one induction on the run. User-defined functions are not covered yet |
| Sequencing merges the choices of consecutive blocks | Holds: `CProg.holdsMF` |
| `failure_monotone` for every well-formed program of such blocks | Holds: `CProg.failure_monotone`, stated on runs of the Yul code |
| Two calls with the same input, one failing | Told apart by site: `toy_second_fails` |
| The theorem is not empty | A concrete precompile for which the toy program returns `true`: `toy_accepts` |

What this document had wrong or left out:

- **`Holds` quantifies over every oracle (§5.3).** A call block's meaning depends on the
  precompile, so its contract is stated at one oracle and then for all precompile functions.
- **A precompile may answer with the wrong length.** The EVM copies the shorter of the answer
  and the requested size over the old memory. The meaning models that exactly, with no
  restriction on the precompile. The price: the output words must be represented before the
  call.
- **Step 3 of §3.3 needs two facts per block**, not one fact about the program: a block that
  ends with the flag set under some choice of failures ends the same way with no failures, and a
  block entered with the flag clear leaves it clear. The prototype states them as two proof
  obligations per block, for a single flag variable. The contract has several flag variables
  (`success`, and `ret` and `out` inside helpers), which is what the static check of §3.3
  generalises to. That check is still untested.
- **Cost.** The generic may-fail machinery is about 840 lines, against 600 planned. A call
  kernel is about 200 lines of proof once about 165 lines of shared lemmas exist.
- **The weaker statement would have saved little:** about 70 lines of site bookkeeping. The
  stronger form you confirmed stays.
- **Not tested:** a call inside a loop; a helper function that contains a call; the Solidity
  shell (the prototype's theorem starts from any state that represents a store).

### 18.2 What the deployed contract is made of

Counted on the Nightfall contract `Halo2VerifierFee12345B8.sol` (3,494 lines, 2,109 statements).

| Statement form | Count | Round 1 kernels |
| --- | --- | --- |
| `let x := e` | 946 | yes |
| `mstore(a, e)` | 327 | only at a literal address |
| `x := e` | 291 | yes |
| `mcopy` | 98 | no |
| bare block `{ … }` | 71 | no |
| `for` | 52, of which 49 with `init` or `post` | only with both empty |
| `if c { several lines }`, body not a revert | 35 | no |
| `if … { revert(0, 0) }` | 26 | yes |
| `x := staticcall(…)` | 14 | round 2 |
| `calldatacopy` | 12 | no |
| Calls to helper functions with pointer arguments, some with several results | throughout | no |
| `switch` | 2, in the quotient interpreter | hand-proved kernel |

The transcript helpers (`common_word`, `common_uncompressed_g1`, `squeeze_to`) take the buffer
pointer as an argument and return the new one. At every call site that pointer is a value known
when the generator runs. The same holds for every loop bound of the main body.

### 18.3 Round 3: one annotated code type (2026-12-21, adopted)

Round 3 (`formal/prototype-code`, 3,886 lines on top of round 1) built what §18.2 called for, and
it holds. I rebuilt it from deleted outputs (27 s), found no `sorry`, no axiom and no
`native_decide`, read the definitions, and ran the check myself on the real excerpt and on six
wrong variants of it.

**What it is.**

- **One type**, `ACode`: Yul with the slot name at each memory access. Constructors: `let`,
  assignment, `mstore` at a slot, `calldatacopy` and `mcopy` over whole words of a region,
  `revert(0, 0)`, block, `if`, `for`, helper call, `leave`, and a hand-proved block from a table.
  A loop carries its count and its body annotated **per iteration**
  (`forN n init c post body`, with `post body : Nat → List ACode`). A helper call carries the
  helper's body annotated **for that call site**. So every annotation names one fixed slot.
- **Erasure**, `emit`: drop the annotations; the result is the printed Yul. The check verifies
  that all iterations erase to the same loop body and each call-site instance to the helper's
  declared body.
- **Meaning**, `sem`: a total function on the variable list and the store. It runs a loop exactly
  `n` times and reads and writes the annotated slots. It never evaluates an address or a loop
  condition.
- **Check**, `check`: a partial evaluator over a static state (scope, statically known variable
  values, the slots whose memory word equals the store). It evaluates every address and every
  loop condition, walks each loop iteration by iteration, and checks a helper's instance at each
  call site. It fails with the path of the statement and the reason.
- **Theorem**, `sound`: if the check accepts, every run of the erased Yul ends as the meaning says
  (normally with those variables and that store, by `leave`, or by `revert(0, 0)`), and such a
  run exists. One mutual induction over the type. It holds for any external-call relation and
  any gas oracle, because this code makes no external call.

| Claim | Evidence |
| --- | --- |
| Round 1's four statement forms follow | corollaries `allRuns`, `someRun`, `rejects_iff`, `ends_iff` |
| Round 1's blocks are instances | their erasure equals round 1's code by `rfl` |
| Real code passes | lines 917 to 1009 of the deployed contract with three helpers (lines 349 to 411): two loops of 19 and 15 iterations, helper calls with pointer arguments, `calldatacopy`. I compared the transcription with the file line by line. The check accepted it on the first attempt; the kernel evaluates it in 0.6 s; soundness applies with no lemma about the excerpt |
| Wrong annotations are refused | a slot one word off, a loop count one too many and one too few, a variable not in scope, a helper instance that is not the helper's body, a store at an address read from calldata: each refused, with the statement and the reason |
| The IR is as long as the Yul | 70 lines of IR for 65 lines of Yul |
| A hand-proved block plugs in | round 1's read loop as a table entry, followed by ordinary code |

**What it changes in this document.** §5 is rewritten after round 4; until then read it with
these changes.

- **Variables are not in the store** (§5.1). `Slot` has memory slots only, and the meaning takes
  the variable list directly. `Rep` becomes an invariant `Inv`: the scope has the static names,
  the statically known values are the real ones, each meaningful slot's memory word equals the
  store, and the machine has not halted.
- **Cursors are ordinary variables** whose value the check knows. They are not part of a
  signature (§5.3).
- **`Sig`, `BlockSpec` and `Holds` are for hand-proved blocks only**, as table entries with a
  static precondition, the static state they leave and a meaning. `Prog.wf` (§5.5) is the check.
- **The weakest-precondition engine (§4) is not used by the code type.** Every case is proved
  directly on the big-step rules. The engine remains for hand-proved blocks.
- **No call summaries.** A helper is checked again at each call site.

**What it does not do.**

- **Constructs still missing:** precompile calls (18 occurrences), `keccak256` (2), the closing
  `return`, the entry checks (`calldatasize`, `extcodesize`, `extcodecopy`). `switch` and
  `continue` occur only in the quotient interpreter, which stays hand-proved.
- **Acceptance for every key.** The check was evaluated on concrete code. Coverage needs a proof
  that it accepts for every loop count. Round 1 had that for its own design; round 3 does not.
- **Facts about the meaning** were proved by unrolling: 152 s for a loop of 19 iterations. The
  algebra proofs need an invariant rule instead.
- **Reads of memory that was never written are no longer noticed**, because every slot starts
  meaningful (the reason is in §18.2: a slot written inside `if c { … }` must stay represented on
  the other path). A separate lint will report them. It is a tool, not part of a proof.
- **The Yul was typed in by hand**, with Solidity constants replaced by their values. In the real
  pipeline the syntax tree is the generator's output, and the shell model (§12) resolves
  constants.

**Consequence for the order of work.** The check runs inside `gen` (PLAN.md §5.7), so for every
output of `gen` it has passed, and `lowering` follows from `sound` alone. No block needs a
lowering proof. What is proved block by block is now only `coverage` (the check always accepts)
and `algebra` (what the meaning computes). The theorems therefore apply to a deployed contract as
soon as `sound` and `algebra` are closed, by running `gen` on that contract's input. Coverage can
close after.

### 18.4 Round 4a: calls, hashing and the failure check in the code type (2026-12-21)

Round 4a (`formal/prototype-merge`, 7,075 lines in `Proto/Code`, of which about 5,700 are the
type, the check and the proofs) merged round 2 into round 3. I rebuilt it from deleted outputs
(31 s) and found no `sorry`, no axiom and no `native_decide`.

**What was built.**

- **Two call constructs**, each the two statements the generator always emits together: revert
  at once on failure or wrong length (`callRevert`), or set a flag variable (`callFlag`). All 18
  `staticcall` occurrences in the deployed contract have one of the two shapes, so `gas()` and
  `returndatasize()` are never expressions.
- **Site numbers.** Each call node carries a number, checked by a separate pass over the syntax
  to increase in program order. The meaning takes the precompiles' behaviour per site.
- **`keccak256` over whole words of a region**, and the closing `return` of one word.
- **One soundness theorem for two worlds.** For every run there is an admissible choice of
  behaviours per site such that the run ends as the meaning says. In the ordinary world the only
  admissible choice is `P`, and a run exists (`holds_ordinary`). In the may-fail world a choice
  is `P` or failure at each site (`holds_mayFail`). Round 2's lemma for call-free code was not
  needed: such code lifts in one line.
- **The flag check**, as designed in §3.3, with one simplification. The meaning keeps a ghost
  cell that is set when a flag call fails, for whatever reason, instead of a "diverged" bit that
  compares with `P`. The check then proves that a `return` is only reached with the cell clear.
- **`failure_monotone_of_check`**, for **any** program that passes the check: if a run in the
  may-fail world returns data `d`, then every run in the ordinary world returns `d`, and one
  exists. No hypothesis about the program. It is stated on halting states only.

| Real code | Result |
| --- | --- |
| The tail of the contract, lines 3426 to 3492, with `ec_pairing`: five calls, a hash over 17 words, the closing return | accepted on the first attempt; kernel check 0.6 s; soundness in both worlds and failure monotonicity with no lemma about this code |
| `batch_invert` on a range of three words, with its caller's test | accepted on the first attempt; 0.7 s |
| `scalar_inv` called from a loop of three iterations | accepted on the first attempt; 0.1 s |

**Wrong variants are refused.** Seven of eight probes were refused for the right reason. One
matters for the register: with the guard before `ec_pairing` removed (line 3484 of the deployed
contract), the check answers "return while an earlier failure is untested". That guard is the
only thing between a failed earlier call and the unconditional `return true` (register B7).

**What was wrong or is still weak.**

- **Flags are dropped across every helper call**, even a helper that makes no flag call. One
  probe shows the check refusing correct code for this reason. It does not affect the deployed
  contract, whose helper calls happen where no failure is untested. To fix: keep the caller's
  flags when the helper's instance makes no flag call.
- **A hand-proved block must not clear the ghost cell.** This is a new obligation on table
  entries (`OGhost`), needed for failure monotonicity only.
- **Not exercised:** the two flag calls in `validate_public_accumulator`, the calls in the
  constructor's precompile self-test, and `batch_invert` at its real size of 29 words.
- **Cost:** the may-fail machinery is about 810 lines, as in round 2 (840), but generic. Call
  soundness is 710 lines, replacing 1,286.

### 18.5 Round 4b: every loop count, meaning rules, kernel scaling (2026-12-21)

Round 4b (`formal/prototype-param`, 2,953 new lines) took round 3's tree and answered the four
questions left open. I rebuilt it from deleted outputs (28 s); no `sorry`, no axiom, no
`native_decide`; the printed axioms are the standard three.

| Question | Answer |
| --- | --- |
| Does the check accept a real loop for **every** count? | Yes, for the instance loop and the advice loop (`instBlockP_accepts`, `advLoopP_accepts`). The check is proved monotone in what it knows (`check_mono`, 1,064 lines); acceptance is proved with lower-bound triples and one loop rule (468 lines). No change to the check's design |
| What does a loop cost? | 185 to 240 lines today. The cause is re-proving, in each obligation, that names the code does not assign keep their known value. A frame lemma should bring it to about 60 (the agent's estimate, not measured) |
| Can the meaning be described for every count without unrolling? | Yes: two rules for `forIter` (176 lines) and 50 to 70 lines per loop, under a second. Round 3 needed 152 s for one count |
| Does kernel evaluation of the check scale? | Time is close to linear, memory is the limit: 35 s and 10 GB for 20,000 executed statements in the plain case, and not feasible (about 55 GB) when the code has many joins and reads. Compiled, the same check takes 1.3 s |
| Lint for reads before writes | 100 lines. On the excerpt it reports one read, `vk[0]`, which the excerpt does not write (the key is loaded before it) |

**What was wrong.**

- **A join of two states could double the list of removed intervals.** Fourteen joins in a row
  gave a list of 344,043 entries. Round 3 did not see it: the kernel is lazy, and the excerpt
  has no memory read after a join. Fixed in the prototype; the representation is replaced in
  the real implementation (§5.5).
- **The check was not monotone in one unreachable case:** a call that declares its results
  kept an old known value of a name that was not in scope. Fixed.

**What was learned about the code.** In the instance loop, only bit 0 of the incoming `success`
matters when there is at least one public input; with none, the whole word matters, because the
final `iszero(success)` sees it untouched (`instBlockP_rejects`). It makes no difference in the
contract, where `success` is 0 or 1 at that point.

**Decisions** (PLAN.md §3, decisions 24 to 28): the address-interval representation; coverage
by triples; the two meaning rules; flags kept across helpers that make no flag call; the
lowering core is now written in the main tree.

### 18.6 The lowering core in the main tree (Phase 3, stages 1 and 2; 2026-12-21)

Rounds 4a and 4b were two trees. They are now one, in `formal/Midfall/{Ir,Proofs,Examples}`:
35 modules, 12,044 lines. I rebuilt the whole tree from deleted outputs (3,867 jobs, 51 s).

| Check | Result |
| --- | --- |
| `sorry`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `implemented_by`, `@[extern]` | none |
| Imports | only the new modules and the Yul semantics; no Mathlib, no Reference, no Spec |
| Axioms of the 44 theorems printed by `Proofs/Checks.lean` | 36 the standard three; 7 `propext` and `Quot.sound`; 1 none |
| Documentation linter | no warning |
| Other warnings | 254, all deprecated lemma names (`if_pos`, `if_neg`); to be renamed |

**What the merge had to change.**

- **The order on static states gained the flags.** Clean is the top; "not clean, no flags" is
  the bottom. `check_mono` now covers `keccak`, the two call statements, `ret` and the flags.
- **`if` with a known condition is checked like one with an unknown condition**: the body from
  the state that knows the condition is non-zero, the continuation from the state that knows it
  is zero. Without this the check was not monotone once flags are in the order. It accepts more
  code than before; soundness was re-proved.
- **A helper that makes no flag call keeps the caller's flags** (decision 27). A probe is
  accepted with the rule and rejected without it (`probe_ok`, `probe_needs_flag`).
- **Sequencing** (`checkL_append`, `Acc.append`): the check of `xs ++ ys` is the check of `xs`
  followed by that of `ys`. With a `leave` in `xs` the leave states agree only up to the order,
  in both directions, because joins are computed on lists.
- **Frame lemma** (`check_frame`): the check changes what it knows only about the names the code
  assigns.

**What it did not deliver.**

- **The 60 lines per loop.** The frame lemma shortens the name-by-name part of each obligation
  from about 19 lines to about 5. The instance loop still takes 231 lines and the advice loop
  206. The rest is the evaluation of the check on the body, the lower-bound states, the
  preconditions and the readable restatement. PLAN.md §5.9 is revised.
- **The address-interval map and its benchmark** (decision 24): not started.
- Numbered strategy comments on about 110 of the 165 long proofs that came from the prototypes.

### 18.7 The vertical slice, first measurement (Phase 4; 2026-12-21)

Four blocks of the verifier, each with its acceptance triple for symbolic sizes and its meaning
in closed form, then the four composed over one layout and one helper table. Outside the tree
(one file, 1,218 lines); typechecked by the coordinator; the 16 main theorems on the three
standard axioms; no `sorry`.

| Block | Code | Triple | Meaning | Yul lines | Proof lines per Yul line |
| --- | ---: | ---: | ---: | ---: | ---: |
| advice read loop (reused from the examples) | 12 | 135 | 142 | 24 | 11.5 |
| squeeze (a helper call) | 4 | 53 | 16 | 8 | 8.6 |
| `x4` powers and `v`, any number of sets, plain variant | 20 | 86 | 115 | 12 | 16.8 |
| `scalar_inv` call (a precompile call that reverts) | 2 | 68 | 42 | 14 | 7.9 |
| the four composed | 9 | 104 | 140 | 2 | |
| shared library found missing | | | | | about 330 lines, once |

Lines are non-blank, with docstrings. The Yul count is the call site plus the helper's body.

**Against the exit criteria of milestone M1** (PLAN.md, Phase 4):

| Criterion | Result |
| --- | --- |
| A loop's triple in at most 80 lines | met: 57 for the loop itself |
| A meaning in at most 80 lines | mixed: 16, 42 and 67 at word level; 96 for the loop |
| At most 15 proof lines per printed Yul line, outside the library | not met for the slice: 16.7. Met per block except the `x4` block |
| No block proof mentions Yul | met, apart from one three-line erasure fact per helper |
| The composed statement in both directions | not met: the rejecting direction is proved; the returning one is true only trivially, because the slice cannot end in `return` yet |
| Each block's text in the Rust output | partly: the printed and tested `x4` block is the truncated variant, the proved one the plain variant |

**What the measurement shows.**

- **A second call of a helper is nearly free.** `squeeze_to` is called 11 times in the deployed
  verifier and `common_uncompressed_g1` 12 times; each further site is an instantiation.
- **Unrolled blocks cost the same for every size.** A block the Rust generator unrolls (a list
  built by `List.range`) is accepted for every length by one induction lemma
  (`Acc.rangeMap`, with `semL_rangeMap` for the meaning): 25 lines for the `x4` block.
- **Composition is where the lines go**: 244 lines for two lines of glue. Most of it is
  intermediate states written out by hand and layout facts restated.
- **The deployed verifier has 2,304 lines of code, 52 loops, 16 functions and 1,141 distinct
  line shapes** once numbers are abstracted (measured on the Nightfall file). So cost scales
  with the number of block shapes, not with the number of lines; the key-dependent
  straight-line parts go through the constructs of §5.6, with one soundness case each.

**What it found missing in the library**, all proved in the slice file and to be moved in:

- triples carried from a small helper table to a larger one (`check_ext`, `Acc1.ext`);
- sequencing of the meaning (`semL_append`) and of the site numbering (`sitesL_append`);
- the rules for unrolled blocks named above;
- soundness for a whole block in the statements' world with the oracle eliminated
  (`holds_block_any`), and the two readings "rejects iff every run reverts" and "returns `w`
  iff a run returns `w`".

**What it found wrong in the design** (decision 44):

- **A triple could not promise that no failure is pending**, because every lower bound had the
  weakest flag state. So no block proved by triples could end in `return`. Fix: a frame lemma
  for the flag fields of flag-free code, and a flag state in the cursor rule.
- **Posts were constants, so composing meant writing every intermediate state.** Fix: every
  post is a function of the pre-state.
- **Names with an index are strings**, and proving `x4_pow_3 ≠ v` cost 39 lines. Fix: a small
  kit proved once.

The second round closes these and measures again before the milestone is judged.

### 18.8 The vertical slice, second measurement and the verdict on M1 (2026-12-21)

One file outside the tree, 2,087 lines; typechecked by the coordinator with the documentation
linter on: no error, no missing docstring, no line over 100 characters; 39 theorems printed,
all on the three standard axioms or fewer.

**What the slice now is.** Each of its statements is the erasure of a decorated builder
(`advLoopPC`, `x4BlockPC` in both variants, the call sites, the glue), and the helper table is
made of the printed helpers (`PFn.sig`). It ends as the verifier does: `mstore(RET, 1)` and
`return(RET, 0x20)`.

**The composed statement**, for every number of advice points, every number of point sets
(at least 1) and both variants of the `x4` block (`slP_returns_iff`, `slP_rejects_iff`,
`slMean_returned_iff`): from a state the invariant relates to the start state,

- some run of the printed Yul returns the 32 bytes of `w` if and only if the closed form
  returns `w`, and then every run does;
- the closed form returns exactly `w = 1`, exactly when every advice point passes the
  helper's checks, `v ≠ 0`, and the modexp precompile answers with 32 bytes;
- the closed form rejects if and only if some run reverts with empty data, and then every
  run does.

**The first piece of the bridge to the field** (`si_inv_link`): with honest precompiles, for a
non-zero `x` below `r`, `scalar_inv` continues with `y` such that `y · x mod r = 1` and
`y < r`. It uses the modexp model and the primality of `r` already in
`Spec/Assumptions/Eip2537.lean`.

| | First round | Second round |
| --- | ---: | ---: |
| Advice loop: meaning | 96 | 78, with a rule for the cursor loop's meaning (28 lines, once) |
| Squeeze: triple, meaning | 53, 16 | 67, 17 |
| `x4` block: triple | 86, one variant | 113, both variants; names kit 30, once |
| `x4` block: word-level meaning | 67, one variant | 116, both variants |
| `scalar_inv`: triple, meaning | 68, 42 | 75, 46; link to the inverse 116 |
| Composition: acceptance | 62 | 65, with no intermediate state written out |
| Shared library found missing | 330 | 880 |

Docstrings and comments are 13 to 25% of each block, so prose is not what the limits measure.

**Against the exit criteria.**

| Criterion | Result |
| --- | --- |
| A loop's triple in at most 80 lines | met: 57 |
| A meaning in at most 80 lines | met for three blocks (78, 17, 46); 116 for the `x4` block with both variants in one proof |
| At most 15 proof lines per printed Yul line, outside the library | met per block: 11.6, 11.0, 15.0, 8.8. Not met for the slice as a whole: 16.2 |
| No block proof mentions Yul | met for execution. Each helper has one fact, decided by evaluation, that its call instance erases to the body in the table |
| The composed statement in both directions | met, and not trivially |
| Each block is a builder whose text is tested | met for the two block builders, against the deployed Nightfall file. The call-site and glue lines are not tested yet, and there is no second file to test against |

**Verdict: go (PLAN.md §3, decision 46).** The two numeric misses have a
cause that does not grow with the contract:

- **Composition is a cost per junction, not per line.** The slice has seven segments and two
  glue lines; its composition (acceptance, site numbering, meaning, lowering) is 345 lines, about
  50 per segment. The whole verifier has about 30 segments.
- **A block with two variants is two meanings.** The truncated variant reassigns a variable
  under the bindings of the powers, which needs its own lookup lemmas.

**What the second round corrected in the first round's decisions.**

- **Flag-free code keeps `clean`, not the flags.** A `let` of a flag expression changes the
  flags, so a frame for both is false. The rule proved is `Acc.clean`: code with no flag call,
  accepted from a lower bound, is accepted from the same state made clean and ends clean. A
  loop that updates a failure flag needs the cursor rule with a flag state; it is stated and
  not proved.
- **Layout facts cannot all live in a block's precondition.** A write kills slots by byte
  overlap, not by region name, so keeping a slot meaningful across another block's writes
  needs the order of the two regions. The facts stay a structure per composition.
- **A helper-table statement is cheapest about the code value**, with one lemma (often
  `rfl`) saying that the value is the builder's erasure.

**Found on the way.**

- `slots` with no argument fails in the tree (`Ir/Layout.lean`): the empty list is spliced
  into `simp only [, …]`. Fixed with the move into the tree.
- **Loading Mathlib changes how `2 ^ 256` elaborates** (through `Monoid.npow`), so a bound
  written in a file that imports Mathlib does not match the core lemmas syntactically and
  `simp` wanders. In such files a bound is closed by `exact` or by `simp only` and
  `Nat.mod_eq_of_lt`. This fixes where the word-to-field bridge is written and how.

**In the tree (2026-12-21).** The slice and its library were moved into the tree by one agent
and checked by the coordinator:

- built from deleted outputs: 3,879 jobs, no error, no Mathlib file compiled; no warning in
  `Ir`, `Gen`, `Proofs`, `Examples`;
- `Reference`, `Spec`, `Statements.lean` and `Gen` are byte for byte what they were;
- 131 axiom reports in `Proofs/Checks.lean`, none outside the three standard axioms;
- the text test: 13 comparisons with the deployed contract, none differs (four new: a squeeze
  call site, a `scalar_inv` call site, the line between the `x4` block and its use, the return
  block);
- both conformance replays agree;
- `slP_holds`, `slP_returns_iff` and `slP_rejects_iff` are word for word the prototype's;
- the cursor rule with a flag list (`Acc1.forCursorPostF`) is the statement the prototype had
  left unproved, proved once; the flag-free rule is its instance with no new obligation.
  `Examples/FlagLoop.lean` uses it for a loop that folds each call's failure into `success`,
  for every count. It is a model of such a loop, not a printed block of the contract;
- no new file is over 500 lines and no line over 100 characters; the documentation linter is
  silent on every new or changed file.

Sizes after the move, code lines without comments. A helper's proofs are counted with the
block that first calls it, and its printed lines (from the deployed file) are in the divisor:

| Block | Printed lines | Triple | Meaning | Proof lines per printed line |
| --- | ---: | ---: | ---: | ---: |
| Advice loop, with `common_uncompressed_g1` | 13 + 53 | 129 | 105 | 3.5 |
| Squeeze call, with `squeeze_to` | 1 + 12 | 46 | 13 | 4.5 |
| `x4` block, both variants | 17 | 110 | 97 + 21 | 13.4 |
| `scalar_inv` call, with the helper | 1 + 26 | 60 | 39 (+ 92 for the link to the inverse) | 3.7 (7.1) |
| Composition (7 segments) | — | 93 | 93 | lowering 46 |

The mover's own table divides each helper's proofs by its one-line call site, which gives 18
for the advice loop; with the helper's 53 printed lines in the divisor it is 3.5. The triple
and meaning columns are the mover's counts, not recounted. These figures are not line-for-line
comparable with the table above, which counted comments too. Shared library added:
`Coverage/{Ext,Seq,Flags,Helpers,Attr}` 488 code lines, the cursor rule 211 in all, the meaning
rules 81 more, `Ir/Names` 28, `Algebra/Word/ModR` 39.

### 18.9 The interpreter as checked code, round 1 (milestone M2; 2026-12-21)

Decision 47 (PLAN.md §3) tried in an isolated project, `formal/prototype-qvm`, on six arms
of the interpreter. Rebuilt by the coordinator from deleted outputs: 70 jobs, no error, no
warning in the project's code; `qBlock_holds` and `qBlock_holds_run` rest on `propext`,
`Classical.choice`, `Quot.sound`; no forbidden construct.

**What is shown.**

- **The check follows the interpreter over a program known at generation.** The loop is
  `forN prog.length`; each iteration reads its opcode and operands from the read-only
  region, and the `switch` is checked on the selected arm only.
- **For every program the Boolean `Qvm.wf` accepts**, the check accepts the whole block
  (`block_ok`), and the block's meaning is the run of a small reference interpreter
  (`block_sem`, to `Qvm.run`). `qBlock_holds_run` composes both with the core's soundness
  into a statement about every run of the printed Yul.
- **No proof about Yul outside the core.** Every interpreter proof is about annotated code.
- **Tests:** two programs accepted; a program byte or operand byte flipped in the payload is
  rejected (four cases); a read of a read-only word after a call wrote over it is rejected.

**What the core gained** (four constructs, 824 non-blank lines, budget 1,500):

| Construct | Check | Meaning |
| --- | --- | --- |
| read-only region in the layout, clause `RomMem` in the invariant | no write may be annotated with it except the load | its meaningful words hold the payload's bytes |
| expression `rom o a w` (`mload(a)` under `byte(0, ·)` or `shr`) | address static, the bytes read lie in the region and give `w` | the constant `w` |
| `switch e n key arm` | `e` static; only the selected arm is checked | the selected arm |
| `codeCopy` (the key load), `ext` (`extcodesize`, `extcodehash`) | the load fills the whole region | the store's region becomes the payload |

**Measured** (proof lines per Yul line, per arm): at most 9; all coverage code of the
interpreter, helpers included, against the arms' Yul: 13.1. Longest proof 73 lines.

**What round 1 does not show** (found when the coordinator checked it against the pin and
the deployed contract):

1. **It modelled another version of the interpreter.** The builder follows the template of
   the `formal/baseline` checkout (1,442 lines, with run-time guards and a failure helper).
   The pin has 1,275 lines and no guard, and the deployed Nightfall contract matches the
   pin. The pin's arms are the modelled arms without the guard statements, so the mechanism
   carries over, but the measurements are for the wrong text, and the behaviour on an
   ill-formed program differs: with guards it always reverts, at the pin it reads memory
   nothing wrote, so there the check must reject it.
2. **The key's address is treated as known at generation** (`Rom.addr : Nat`, a literal in
   the code). In the contract it is the variable `vk`, read from an immutable set at
   deployment (`Spec/Shell.lean:217-219`), and `Linked` speaks of the code at that value.
   The read-only record must name the variable, not a number.
3. **The stress case is missing, and it is not the one planned.** The deployed interpreter
   has eleven arms: `push_mem_u16`, `add`, `neg`, `mul_const_u8`, `add_mem_u16`,
   `mul_mem_u16`, `modarith7`, `native_permutation`, `native_lookup`, `native_identity`,
   `fold_selector`. (Corrected 2026-12-22: this list first said ten and left out
   `fold_selector`, whose arm comes after the inner `default` of the native switch; see
   §18.10.) Four of the six modelled arms are among them. `affine_sum`, the planned stress case, is
   not in the deployed contract. `modarith7` is: 114 code lines, nine loops whose bounds
   are decoded from the program, two branches on program bytes, full-word reads of the
   program that are split afterwards.
4. **The check's running time on a program of the deployed size (4,559 bytes) is not
   measured.**

**Confirmed on the deployed contract:** the payload is 17,056 bytes (533 whole words) and
continues for 5,760 bytes after the padded program, so a full-word read at the last
instruction stays inside it. The payload ends where the challenge region begins (`0x69a0`).

**Verdict.** The four numeric criteria of M2 are met on the six arms. M2 is not judged
passed until round 2 (started the same day) redoes them on the pin's text, with the key's
address as a variable, `modarith7` in full, one native arm as a frame, and the check timed.

**Consequence for the statements.** None. One reading becomes explicit: `Lowering` for the
interpreter follows from the check having accepted the block at generation; the theorem
"every well-formed program is accepted" is needed for `Coverage` only.

**Answered by the user after this round** (PLAN.md §2): version 1 proves the arms of the
deployed contract first (eleven, not ten as the question said; §18.10); the interpreter gets no run-time guards in either layout mode; the
`raised` layout keeps the free-pointer guard; the size targets are guides, not limits.

### 18.10 The interpreter as checked code, round 2, and the verdict on M2 (2026-12-22)

Round 2 in the same isolated project, on the pin's text. Rebuilt by the coordinator from
deleted outputs: 74 jobs, no error, no warning in the project's code; `qBlock_holds_run`,
`qBlock_holds`, `block_ok`, `modarith7_ok`, `block_sem`, `ma7_sem` rest on `propext`,
`Classical.choice`, `Quot.sound`; no forbidden construct; no Yul-level term in any
interpreter proof file.

**What changed against round 1.**

- **The pin's text.** No guard statement; failures are the pin's `revert(0, 0)`. A program
  with a wrong stack discipline is now rejected by the check (`pBad`: the popped word is not
  at the address of a stack slot).
- **The key's address is a variable.** `Rom` is `{name, var, bytes}`. The invariant gains a
  clause, vacuous where the variable is not in scope:

  ```lean
  def RomVar (L : Layout) (env : ExecEnv) (ns : List String) (V : Vars) : Prop :=
    ∀ ro, L.rom = some ro → ro.var ∈ ns →
      ∃ a, look V ro.var = some a ∧ (env.extCodeOf a).drop 1 = ro.bytes
  ```

  The check refuses any assignment to that variable. `RomEnv` is gone.
- **Arms:** `push_mem_u16`, `add`, `neg`, `mul_const_u8`, `add_mem_u16`, `mul_mem_u16`, a
  native arm as a frame around a body given by hypotheses (accepted, no call site, a
  meaning), and `modarith7` in part.
- **Full-word reads of the program** are `rom .word` reads folded through the existing
  `byte`, `shr`, `and`. No new read form. The payload must continue 32 bytes after the
  program; tested both ways.

**`modarith7`.** Proved: the header (flags, the two branches on program bytes, the five
counts), the spill, the first loop group and the final push. The other four loop groups are
proved for zero iterations, and `Qvm.wf` rejects a program that uses them. The check itself
accepts an instance with all groups (a test, not a theorem).

**Measured.**

| Part | Yul lines | Acceptance proof | Meaning proof |
| --- | --- | --- | --- |
| six small arms | 3 to 10 each | 16 to 34 each | 1 to 7 each |
| native frame | 6 | 24 | 13 |
| `modarith7` header and spill | 25 | 101 | 11 |
| `modarith7` first loop group | 13 | 149, plus a loop rule of 75 used by every group | 56 |
| `modarith7` end | 6 | 61 | 17 |

Core growth against the base: 679 non-blank lines (round 1: 598 in existing files plus the
new file; round 2 added 83). Longest proof 102 lines (`pre_ok`), over the guide of 100.

**The check's running time** (the prototype's figures, not re-run by the coordinator): 6.6 s
for a program of 4,455 bytes, quadratic in the length. The cause is the representation: the
payload is a list, so each read walks from its start, and the layout re-encodes the program
on each call. To be made linear when the core moves into the tree.

**What the deployed program is** (decoded by the coordinator from the deployed key contract,
whose 533 payload words reconstruct the 17,056 bytes; the program is 4,559 bytes at payload
offset `0x1a40`):

- **101 instructions, eleven opcodes:** `fold_selector` 21, `mul_const_u8` 20, `modarith7`
  16, `push_mem_u16` 12, `mul_mem_u16` 12, `add` 7, `neg` 5, `native_identity` 4 (indices 0
  to 3), `add_mem_u16` 2, `native_permutation` 1, `native_lookup` 1.
- **Every value is consumed by `fold_selector`**, which follows `mul_const_u8` (17 times) or
  `modarith7` (4 times). A native arm follows a `fold_selector` or another native arm, so no
  native arm ever discards a live value. There is no `fold_main`.
- **`modarith7` uses four of its five loop groups:** linear in 12 instances (at most 4
  blocks), row in 10 (at most 15), memory terms in all 16 (at most 14), products in 10 (at
  most 57). The pairwise group is never used. Flags: seed in all, condition in 12.
- **The stack never holds more than one spilled word**, and the program satisfies the stack
  discipline with nothing left at the end.

**A correction.** The list of deployed arms in §18.9 and in the question put to the user
said ten. It is eleven: the count had stopped at the `default` of the inner switch of
`native_identity`, and `fold_selector` comes after it. The prototype's agent pointed at the
gap (nothing in the list consumed a value). Round 1 modelled `fold_selector` on the guarded
text; it has to be redone on the pin's.

**Verdict: M2 is passed, decision 47 stands.**

- (a) One loop theorem for a symbolic well-formed program: met (`loop_ok`, `block_ok`).
- (b) No proof about Yul outside the core: met.
- (c) Proof lines per Yul line per arm: 5 to 8 on the small arms, 4 on the `modarith7`
  header, 11.5 on its first loop group, against a guide of 15.
- (d) Core growth: 679 lines against a budget of 1,500.

**What M2 leaves open.**

1. Three loop groups of `modarith7` that the deployed program uses (row, memory terms,
   products), and `fold_selector` on the pin's text. The agent's estimate: 150 to 250 lines
   per group.
2. The bodies of the three native arms and the generated code after the loop: 561 and more
   code lines of per-circuit arithmetic in the deployed contract.
3. Where the costly half of these proofs is needed at all. The acceptance lemmas ("every
   well-formed program is accepted") serve `Coverage` only; `Lowering` follows from the
   check having run. Put to the user as the next grilling question (PLAN.md §3, decision 52).

**Answered (2026-12-22).** The user chose to prove the compiler of the per-circuit
arithmetic over checking its output (PLAN.md §2 and §3, decision 52). So the acceptance
lemmas are needed, `Coverage` for the interpreter is proved through the compiler (decision
50), and no polynomial comparison runs inside the generator.

### 18.11 The interpreter as checked code, round 3: all deployed opcodes (2026-12-22)

Rebuilt by the coordinator from deleted outputs: 78 jobs, no error, no warning in the project's
own files; `qBlock_holds_run`, `block_ok`, `block_sem`, `loop_ok`, `loop_sem`, `iter_sem`,
`modarith7_ok`, `ma7_sem` and the group lemmas on the three standard axioms; no forbidden
construct; no Yul-level term in the interpreter's proof files (4,644 lines in the `Qvm`
directories).

- **Covered now:** the eleven deployed opcodes. New: `fold_selector` on the pin's text; the
  row, memory-term and product groups of `modarith7`, each for any count below 256; frames
  for `native_lookup` and `native_identity`. The groups share one loop rule and one record
  lemma, so a further simple group costs about 15 lines.
- **The deployed program, run by the coordinator** (`lake exe deployed <key contract>`, which
  reads the file in place): 17,056 payload bytes, 101 instructions; re-encoding gives the same
  bytes; the model's addresses equal the deployed ones; `Qvm.wf` holds (12 ms); `checkL`
  accepts the block (9 s); with one program byte changed it refuses. This is compiled code,
  not a kernel proof.
- **What the comparison with real data corrected in the model:** a header of `0x400` bytes
  precedes the constant table; an unused word lies between the accumulator and the powers;
  power 0 is never written; the program needs the two extra native frames.
- **Limits.**
  - The native bodies are parameters of the theorems, and empty in the run. The deployed ones
    use the memory at the stack base as scratch. That they meet the hypotheses is not tested.
  - The start state is assumed: the bucket and power loops before the interpreter and the
    identities computed inline are not modelled.
  - The pairwise group of `modarith7` is refused by `Qvm.wf` when it is not empty.
  - The emitted Yul is not compared with the deployed text in the prototype. The main tree
    compares the loop head and six arms.

### 18.12 The interpreter in the main tree (2026-12-22)

Rebuilt by the coordinator from deleted outputs, then again after the change of decision 56 was
merged: no error, no warning in `Ir`, `Gen`, `Proofs`, `Examples`; every axiom report within the
three standard axioms; 60 text comparisons, none differs; both conformance replays agree.

- **Where:** instructions and encoding `Ir/Qvm/Instr.lean`; builder `Ir/Blocks/Quotient/`;
  acceptance `Proofs/Coverage/Blocks/Quotient/`; meaning `Proofs/Algebra/Meaning/Quotient/`;
  the composed theorems `Examples/Qvm.lean` (`qBlock_holds`, `qBlock_holds_run`).
- **One builder.** `qBlockPC` carries the comments and is what the text test prints; `qBlock` is
  its erasure and is what the theorems are about.
- **The native bodies of the deployed contract** (`test/qvm`, which reads them in place): the
  check accepts all six from the bound the theorems ask, and gives the bound back. They use 54,
  12 and 1 words of the stack's memory as scratch, which the bound allows. No body calls a
  precompile.
- **The deployed program with these bodies:** the check accepts the whole block in 0.18 s; with
  one program byte changed it refuses. This is compiled code, not a kernel proof.
- **Limits.**
  - The hypothesis `hnat` (a body means a given function of the store, and does not depend on
    `q_pc`) is not proved for the deployed bodies. Each was run on one made-up store, at two
    places of the program, with the same result: evidence, not proof.
  - The pairwise group of `modarith7` is printed and compared, and `Qvm.wf` refuses it.
  - The loops that zero the buckets and fill the powers, the identities computed inline and the
    code after the interpreter are not in the block. `QPre` states what it assumes of the start.
  - `qBlock` begins with its own key load. In the deployed contract the load comes much earlier,
    so the generator composes `loop_ok` and `loop_sem`, not `block_ok`.
  - Nothing says yet that `Qvm.run` computes the circuit's quotient numerator. That is the
    compiler's theorem (§7.4).
