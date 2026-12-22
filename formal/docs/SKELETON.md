# Skeleton of the later phases: algebra, planner, compiler, coverage, text, assembly

Written 2026-12-22 by the skeleton pass (PLAN.md §7.2, decision 64). It turns the later phases
into tasks whose statements are fixed, so that an agent proves or ports and does not design.
SPEC.md and PLAN.md are not changed by this file; §13 lists what should be corrected in them.

## Changed after work started

- **S1 to S3: the three statements are unchanged, but their theorems need key hypotheses**
  (§3.1, "What S1 must assume"). Without them `SchedRead` is false at `x = 0` for a key with
  two or more rotations and no commitment opened at two of them: Rust groups opening points by
  value (`proofs/src/poly/kzg/utils.rs:46-65`), the sets merge, and fewer evaluations are read.
  `Plan.build` refuses such a key (`PlanError.pointSetsFixed`), so the hypotheses follow from
  `gen H I = .ok A`.
- **S2 (`SchedWire`) and S3 need one more codec law**, `ofCompressed? (toCompressed Q) = some Q`
  (finding F1, §12.1). Settled on 2026-12-22: the user approved it as a field of `G1CodecLaws`
  (PLAN §3 decision 75). S1 to S3 are proved, in `Proofs/Algebra/Schedule/`. For S1 one condition
  on the key is enough, `PointSetsFixed vk F`; it replaces conditions 2 to 5 of §3.1.

**How to read the marks.**

- **[elaborated]**: Lean accepted the definition or statement, in a copy of the tree that
  is not kept, in the folder `Skeleton/` (six files, §1.2).
  "Derived" means the proof is complete and has no `sorry` of its own.
- **[sketch]**: written here only. Its exact form is the first step of the task that owns it.
- **Fact**: read in a file or measured by a command given here. **Judgement**: my conclusion; it
  can be wrong and is the first thing a reviewer should attack.
- Sizes are estimates. None was measured unless it says so.

Terms are meant to be those of `GLOSSARY.md`, which was not re-read in this pass; a term that
disagrees with it is an error of this file.

## 1. Summary

### 1.1 The design in one page

1. **`gen` is a pipeline**: `Plan.build : GenInput → Except PlanError Plan`, then an assembler
   that builds the code from the plan and runs the checking passes. Every refusal is in
   `Plan.build`; the assembler fails only if a check fails. [elaborated: `Pipeline`]
2. **`GenFacts I A`** is the record of what the checking passes establish about one output:
   the main block is checked (`MainChecked`, exists), the first block is checked, the guard is
   the first statement for `raised`, and the generated shape checks imply the ABI decoder's
   checks. `gen_facts` is proved by unfolding `gen`, not by reasoning about the planner.
   [elaborated]
3. **Lowering, failure monotonicity, the guard and memory safety** follow from `GenFacts` by
   three shell theorems proved once for every artifact (L1, L3, L4) and the existing
   `memorySafe_of`. [elaborated; the four headline statements are derived from L1, L3, L4]
4. **Algebra** is split in six parts for one call: three facts about the Reference's read
   schedule, part 1 (words refine a typed verdict), part 2 sound, part 2 complete.
   `Statements.Algebra`, with `RustConstants E` (decision 68), is derived from them with no
   `sorry`. [elaborated, derived]
5. **The typed program is kept**, as a chain of stage functions over field and group values,
   one per block family, in the contract's order. A block refines a stage; refinement
   composes. [elaborated: `Refines`, `Refines.comp`, `Refines.verdict`, derived; the state
   records, the stage signatures in the contract's order, Part 1 split into a good-path half
   and a garbage half with `Part1` derived from them, and two stages stated exactly, one of
   them tested on small cases, `Skeleton/Stages.lean`]
6. **The planner has no fixed point in Lean**, under two checked conditions on addresses with
   a named error (§7). The Rust loops are then facts to test, not to prove.
7. **`Supported`** gets its missing conjuncts (§6), with a decidable Boolean mirror tested on
   every corpus circuit, so the fallback stays honest.
8. **Printed text**: a statement on token streams rather than a parser is recommended, with
   the same kind of trust and less proof (§10). Both candidates are elaborated. For approval.

### 1.2 What Lean accepted, and the command

In the copy (toolchain `lean-4.35.0`), from inside `…/skel/formal`:

```
export PATH="$PWD/.toolchain/lean-4.35.0-darwin_aarch64/bin:$PATH"
lake build Midfall.Statements Midfall.Proofs.Lowering.Window   # after copying the three files below
lake env lean -o .lake/build/lib/lean/Skeleton/Algebra.olean Skeleton/Algebra.lean
lake env lean Skeleton/Main.lean
lake env lean -o .lake/build/lib/lean/Skeleton/Typed.olean Skeleton/Typed.lean
lake env lean Skeleton/Stages.lean
lake env lean Skeleton/Plan.lean ; lake env lean Skeleton/Text.lean
```

The copy took `Midfall/Statements.lean`, `Midfall/Spec/Input.lean` and
`Midfall/Spec/Assumptions/TwoAdicity.lean` from the real tree as of this pass, so the statements
carry `RustConstants E`. Lake rebuilt seven modules of this package and nothing of mathlib or
ArkLib.

| File | Result | `sorry` |
| --- | --- | --- |
| `Skeleton/Algebra.lean` | no error, no warning | none. `#print axioms algebra_of_parts`: `propext`, `Classical.choice`, `Quot.sound` (run after the copy of `Statements.lean`) |
| `Skeleton/Main.lean` | no error | four, all declared tasks: `DecoderOk` (a definition), `shell_lowering`, `shell_failure_monotone`, `guard_rejects`. `#print axioms main_all`: the three above and `sorryAx` |
| `Skeleton/Typed.lean` | no error, no warning | none |
| `Skeleton/Stages.lean` | no error; 11 `#guard` tests pass | two proofs, both tasks: `fEval_ref` (V6a), `refines_v` (W6c). No definition is a `sorry` |
| `Skeleton/Plan.lean` | no error | eight, all definitions marked as porting tasks |
| `Skeleton/Text.lean` | no error | four definitions (the readers, the token printer, the parser of candidate A) |

Not elaborated: the part-1 and part-2 statements of the other stages, the bodies of the
stage functions other than `f_eval` and `v`, the new conjuncts of `Supported`, the coverage
lemmas, the round-trip lemmas. Tested on small cases: `fEval_ref` only (§3.5). The other
checks for falsity in §12 are arguments.

### 1.3 Findings that need a decision

- **F1 (settled, decision 75).** `Statements.Algebra` was false for a codec that loses a point
  (§12.1; proved in Lean). `G1CodecLaws` has the missing law now.
- **F2 (settled, decision 75).** Printed text: candidate B (§10).
- **F3 (taken as technical choices by the coordinator, to log in PLAN §3).** `payloadSize`,
  `shortAddrs`, `constSlots` and `pointSetsFixed` narrow the class; every recorded circuit
  is inside (§6, §7).
- **F4.** The cost of the corpus circuits other than Nightfall inside decision 65 (§8.3).

## 2. Top level: the eight statements from the intermediate ones

All of this section is [elaborated] in `Skeleton/Main.lean`.

```lean
structure HeadChecked (A : Artifacts) : Prop where
  block   : A.headGuard = emitL A.headCode
  checked : ∃ R, checkL A.ctx none ⟨["shell_selector"], [], A.ctx.L.entryD 0 0, true, []⟩ 0
              A.headCode = .ok R
  sites   : sitesL A.headCode 0 = some 0

structure GenFacts (I : GenInput) (A : Artifacts) : Prop where
  main    : Midfall.Proofs.Lowering.MainChecked I A
  head    : HeadChecked A
  guard   : I.render.layout = .raised → ∃ rest, A.code =
              .ifNZ (.op2 .gt (.load (.lit 0x40) "fmp" 0) (.lit (lowBase .raised))) [.revert0] :: rest
  decoder : ∀ fmp W P H call, Meaning.Accepts A fmp W P H call → DecoderOk call.calldata
```

In words. `main`: the five facts the memory-safety theorem already takes. `head`: the first
assembly block is the erasure of its annotated code, the check accepts it from the scope the
shell has there, and it calls no precompile. `guard`: for `raised`, the main code starts with
the layout guard. `decoder`: whenever the meaning accepts, the nine checks of solc's ABI decoder
pass on the calldata. This last field is a fact about the meaning of the shape-check block
(`VkLoading.yul:102-112`) and of the head guard, so it is proved once for those two builders
(task L2), not per key.

`DecoderOk` is a `sorry` definition in the skeleton. Task L0 writes it: the nine comparisons of
`Shell.abiDecodeVerifyProof` as a decidable predicate on the calldata bytes.

The three shell theorems, one proof each for every artifact:

```lean
theorem shell_lowering (f : GenFacts I A) (fmp W P H call) (hl : Linked A W) :
  Contract.Accepts A fmp W P H call ↔ call.value = 0 ∧ Meaning.Accepts A fmp W P H call      -- L1
theorem shell_failure_monotone (f : GenFacts I A) (fmp W P H call) (hl : Linked A W) :
  Contract.AcceptsDespiteFailures A fmp W P H call → Contract.Accepts A fmp W P H call        -- L3
theorem guard_rejects (f : GenFacts I A) (fmp W P H call)
  (hr : I.render.layout = .raised) (hf : I.layoutBase < fmp.toNat) :
  ¬ Meaning.Accepts A fmp W P H call                                                          -- L4
```

Derived from them, with no `sorry` in the derivation: `lowering_of_facts`,
`failureMonotone_of_facts`, `guardFailsClosed_of_facts` (L1 then L4), `memorySafe_of_facts`
(the existing `memorySafe_of`), `coverage_of`, and

```lean
theorem main_all (p : Pipeline)
  (hf   : ∀ H I A, p.gen H I = .ok A → GenFacts I A)
  (halg : AlgebraParts p.gen)
  (hb   : ∀ I, Supported I → ∃ pl, p.build I = .ok pl)
  (ha   : ∀ H I pl, Supported I → p.build I = .ok pl → ∃ A, p.assemble H I pl = .ok A) :
  Lowering p.gen ∧ Algebra p.gen ∧ CertifiedGenerator p.gen ∧ Coverage p.gen ∧
  FailureMonotone p.gen ∧ GuardFailsClosed p.gen ∧ SoundDespiteFailures p.gen ∧ MemorySafe p.gen
```

So the whole project reduces to four obligations: `hf` (task G1), `halg` (§3), `hb` (§6, §7)
and `ha` (§9). `Main.lean` of the library is `main_all` applied to them.

**Judgement on L1.** It is the largest of the three: a walk of `Shell.runtime` (prologue,
dispatcher, value check, decoder, first block, `bindVk`, main block, `returnFalse`) using
`holds_block_any`, `block_returns_iff`, `block_rejects_iff`, `block_next`, `inv_entry` and
`linked_callState`. Two points an agent must not rediscover:

- The decoder runs before both generated blocks. If it reverts, the contract rejects, so the
  right-to-left direction needs `decoder` to show it did not. Left to right needs nothing.
- When the main block ends normally (`.next`), the shell returns `false`. So `Meaning.Accepts`
  must be matched with "the block halts returning the word 1", which is `block_returns_iff`.

## 3. The algebra bridge

### 3.1 The composition (all [elaborated], derived)

For one call, with `K : List WireSlot` the kinds of the proof's messages in read order and `k₁`
the number of messages read before the lookup inversion (both from the plan):

| Name | Statement in words | Task |
| --- | --- | --- |
| `SchedRead E H F vk K` | every complete read of the Reference gives messages of kinds `K` | S1 (started) |
| `SchedWire E H F vk K` | a message list of kinds `K` on which the message-level run succeeds is what the Reference reads from its wire bytes | S2 (started; see F1) |
| `SchedPrefix E H F vk K k₁` | on such wire bytes, the first half of the run, if it succeeds, has read exactly the first `k₁` messages | S3 (started) |
| `Part1 g1 ni K Tacc M cd` | the meaning accepts exactly when the calldata is the contract encoding of `ni` inputs and messages of kinds `K` that the typed verdict accepts | W-tasks |
| `Part2Sound … Tacc` | typed accepts ⟹ Reference accepts on those messages, or the lookup inversion panics (A1), or the batched pairing cancels (A3) | V-tasks |
| `Part2Complete … Tacc` | Reference accepts ⟹ typed accepts, or the evaluation challenge is in the domain (A2) | V-tasks |

`AlgebraParts gen` says: under the hypotheses of `Statements.Algebra` except "not excluded",
there are `K`, `k₁` and `Tacc` with the six parts. `algebra_of_parts : AlgebraParts gen →
Statements.Algebra gen` is derived. Its steps, each a derived lemma:

- `accepts_iff_msgs`: `Reference.Accepts` is "some messages of kinds `K` and `ni` inputs
  encode to the calldata, `verifyMsgs` accepts them, and `accumulatorOk`". From the existing
  `accepts_iff`, `SchedRead`, `SchedWire`, `prepareMsgs_of_verifyMsgs_ok`.
- `a1_of_msgs`, `a2_of_msgs`, `a3_of_msgs`: the three events stated on messages give the three
  exclusions stated on calldata. `a1` uses `SchedPrefix`; `a2` and `a3` use `SchedWire`.
- `readKindsDetermined_of`: `SchedRead` implies the existing hypothesis `ReadKindsDetermined`.
- `algebra_call`: the two directed implications of decision 21 (sound unless A1 or A3;
  complete unless A2).

**Where the schedule lemmas of `Spec/Exclusions.lean` go.** `ReadKindsDetermined` is implied
by `SchedRead` and is no longer a separate task. `ReadKindsPrefix` and `PrefixRunDetermined`
are hypotheses of the two sanity theorems (`not_accepts_of_…`) only; the algebra proof does
not use them, it uses `SchedPrefix`. S3 should prove them from the same induction, to close
the sanity theorems; nothing else waits for them.

**What S1 must assume** (the statements stay as they are; these are hypotheses of the
theorems `schedRead`, `schedWire`, `schedPrefix`, all consequences of `gen H I = .ok A` and
`Decodes`):

1. `E.dummyQueries = false`.
2. `orderExactly vk.domain.omega (2 ^ vk.k)` (`Supported.domain`).
3. The rotations of the queries are distinct modulo `n = 2 ^ k`: two different rotations
   `a ≠ b` in the query list have `(a - b) % n ≠ 0`. With 2, the points `x·ω^a` are distinct
   for `x ≠ 0`.
4. (Replaced by `PointSetsFixed`, PLAN §3 decision 76.) `PointSetsStable`: the queries use at most one rotation, or two queries of
   `collectQueries` have the same one-piece commitment slot and different rotations. Then at
   `x = 0` (reachable, since `H` is any function) `constructIntermediateSets` returns the
   duplicated-query error before the `q` evaluations are read, so no read is complete and
   `SchedRead` holds; the contract rejects too (two equal points in a set make a Lagrange
   denominator zero and `scalar_inv` reverts).
5. Exactly one `linear` commitment is among the queries. Rust compares `linear` commitments
   by value (`kzgCommitBeq`, `MultiOpen.lean:88-94`; `contract-improvements.md` B1 leaves it
   open). With one, nothing can coincide. To confirm in S1 from `collectQueries`.

Other places where equal values could matter, checked for this pass: one-piece commitments are
compared by slot, not value (`kzgCommitBeq`), so two equal advice commitments do not merge;
`x3` equal to an opening point is rejected by both sides (§3.4, stage 6); a zero lookup
denominator is A1; `x` in the domain is A2 and the contract reverts. Not checked: equal
rotation points produced by `vk.cs.blindingFactors` (the `l_last` rotation) coinciding with a
gate rotation; hypothesis 3 covers it only if that rotation is in the list it quantifies over.

### 3.2 Is the typed program the right decomposition? (judgement)

Yes, in this form: **stage functions over field and group values, in the contract's order,
with one representation relation.** Nobody has to trust it: it sits between two proved sides.

Why not go straight from words to the Reference: every memory proof would carry the
exclusions and the Reference's monadic shape; the `formal/baseline` attempt had that shape
and did not close (ADR 0001; §11). Why not a typed program in the Reference's order: the
contract fuses the MSMs, batches the two pairings, folds selectors in buckets and inverts in
a batch; part 1 would then prove algebra inside memory proofs. With the contract's order,
part 1 is only "this word is that field element" and part 2 is only algebra over `Fr` and `G₁`.

The existing meaning lemmas (`advLoopP_sem`, `sq_sem`, `x4_sem`, `si_sem`, `block_sem`,
`Qvm.run`) are closed forms on words with a reading modulo `r`. Each W-task wraps one of them
into a `Refines` statement; none is redone.

### 3.3 Refinement (all [elaborated], derived, `Skeleton/Typed.lean`)

```lean
def seqM (m₁ m₂ : Vars → Store → Res) : Vars → Store → Res        -- what semL_append computes
def Refines (Rin : α → Vars → Store → Prop) (Rout : β → Vars → Store → Prop)
    (f : α → Option β) (m : Vars → Store → Res) : Prop :=
  ∀ a V σ, Rin a V σ → match f a with
    | some b => ∃ V' σ', m V σ = .next V' σ' ∧ Rout b V' σ'
    | none   => m V σ = .reject
def RefinesVerdict (Rin) (f : α → Bool) (m) : Prop :=
  ∀ a V σ, Rin a V σ → if f a then ∃ σ', m V σ = .returned 1 σ' else m V σ = .reject
theorem Refines.comp    : Refines R₁ R₂ f m₁ → Refines R₂ R₃ g m₂ →
                          Refines R₁ R₃ (fun a => (f a).bind g) (seqM m₁ m₂)
theorem Refines.verdict : Refines R₁ R₂ f m₁ → RefinesVerdict R₂ v m₂ → R₁ a V σ →
                          ((∃ σ', seqM m₁ m₂ V σ = .returned 1 σ') ↔ (f a).any v = true)
```

`none` is how garbage rejects: a stage returns `none` exactly when the contract reverts there
(a point not on the curve, a scalar not below `r`, a failed pairing). The block's meaning is
then `.reject`. There is no "garbage state": a stage either produces a represented state or
the run has ended.

### 3.4 Part 1 in two halves, and the stages

**Why two halves.** The contract validates late. A commitment's coordinates are range-checked
when it is read, but whether it is a point of the group is found only by the precompile call
that takes it, and the PCS section's MSM and ADD calls only clear `success`
(`kzg/mod.rs:1676-1683`, `:1722-1741`); the first check after them is `FinalPairing.yul:78`.
So on arbitrary calldata the flag can be 0 across a cut, and no typed state of decoded points
exists. A chain of `Refines` over all calldata is false. Part 1 is therefore
[elaborated, `Skeleton/Stages.lean`]:

```lean
def GoodPath g1 ni K Tacc (M : Bytes → Prop) : Prop :=      -- (a)
  ∀ inst ms, inst.size = ni → ms.map Msg.slot = K →
    (M (calldataOf g1 ms (inst.toList.map frWord)) ↔ Tacc inst ms)
def Garbage g1 ni K (M : Bytes → Prop) : Prop :=             -- (b)
  ∀ cd, M cd → ∃ inst ms, inst.size = ni ∧ ms.map Msg.slot = K ∧
    cd = calldataOf g1 ms (inst.toList.map frWord)
theorem part1_of_halves : GoodPath g1 ni K Tacc M → Garbage g1 ni K M → ∀ cd, Part1 g1 ni K Tacc (M cd) cd
theorem garbage_of_part1 : (∀ cd, Part1 g1 ni K Tacc (M cd) cd) → Garbage g1 ni K M
```

Both theorems are derived with no `sorry`. The second shows (b) asks nothing that `Part1` did
not already ask.

- **(a) Good path**: when the calldata is the encoding of `ni` instances and messages of
  kinds `K`, the meaning accepts exactly when the typed verdict does. Proved by the chain of
  `Refines`. On such calldata the key check (under `Linked`), the shape checks and every
  canonicality check pass, and every MSM and ADD call succeeds because its inputs are
  encodings of group elements. So `success = 1` at every cut, and `Flags` is true there.
- **(b) Garbage**: if the meaning accepts a calldata, it is such an encoding. Proved at word
  level (task W0) from what an accepting run has passed: the head and shape checks, the
  canonicality of every scalar, and the success of a precompile call on every point.

**What validates each part of the calldata** (for W0; lines read with `grep`, bodies not read
in full):

| Part | Validated by | Status |
| --- | --- | --- |
| ABI head words | first assembly block | read |
| proof length, instance count, calldata size | `VkLoading.yul:102-113` | read |
| each instance below `r` | `TranscriptProofParser.yul:63`, check `:68` | read |
| accumulator limbs and points | `validate_public_accumulator`: limbs, non-zero, then a one-pair MSM per point (`AccumulatorHelpers.yul:279-281`), check `VkLoading.yul:131` | read for the left point; the right point (`:414`) not read |
| each proof scalar canonical | `TranscriptProofParser.yul`, deferred to the check at `:420` | comment and check read; the loop not |
| each proof point: coordinates in range | `common_uncompressed_g1` (`TranscriptProofParser.yul:84-85`) | comment read |
| each proof point: in the group | **only as an input of a later MSM**: the final MSM (`kzg/mod.rs:1676-1683`), `x3·pi` (`:1735-1741`); flag checked at `FinalPairing.yul:78` | **not verified per message kind** |

The last row is the open risk of (b). W0's first step: for each of the kinds (advice, lookup
multiplicity, lookup helper, lookup accumulator, permutation product, trash, quotient limb,
`f_com`, `pi`), name the MSM call that takes the point, including when its scalar is zero.
`contract-improvements.md` B2 claims every point reaches an MSM or the pairing; it gives no
list. **A point that no checked call takes is a finding**: the contract would accept a
calldata that is no encoding, `Garbage` and `Statements.Algebra` would both be false, and it
goes to the user. Also to confirm in W0: that the honest precompile model fails on an
off-group point whose scalar is zero (EIP-2537 requires the subgroup check for every input).

**The stages of the good path** [elaborated: `Decoded`, `AccPts`, `Challenges`, `Lagrange`,
`Linearized`, `PairIn`, the record `Stages`, `Stages.run`]. Order: the contract's
(`Halo2Verifier.sol:111-125`). Cuts are at the closing checks; the PCS section has none, so
it is one stage with the accumulator batching, cut at `FinalPairing.yul:78`.

| # | Stage | Section, closing check | `none` on the good path when | Reference counterpart |
| --- | --- | --- | --- | --- |
| 1 | entry: head, key, shape | first block; `VkLoading.yul:89`, `:113` | never (`Linked`; the calldata is an encoding) | `Decodes`; `calldata_roundtrip` |
| 2 | `accumulator` | `VkLoading.yul:130-131`, **before the transcript** | a limb is not canonical, a point is zero or not in the group | the decoding inside `accumulatorOk` |
| 3 | `transcript` | `TranscriptProofParser.yul`, `:68`, `:420` | never, **if the reader accepts the identity point**; to confirm in W3 (if it rejects it, the stage is `none` there and V1 must show Rust rejects too) | `parseTrace`, the reads of `readAlgebra` and of the PCS |
| 4 | `lagrange` | `Lagrange.yul:89` | `x` is in the domain: `batch_invert` clears `success` (`contractLagrangeRevert_iff`) | `readAlgebra` (`xn`, `lIS`) |
| 5 | `quotient` | `QuotientAndLinearization.yul`, none | never (the lookup inverse of 0 is 0: A1 lives here) | `partiallyEvaluateIdentities`, `computeLinearizationCommitment`, `collectQueries` |
| 6 | `finish` | `Pcs.yul` and `FinalPairing.yul:1-78` | `x3` equals an opening point, or two points of a set are equal: `scalar_inv` of zero reverts (`kzg/mod.rs:1366`, `:1445-1455`, coordinator's lines) | `multiPrepare` (`fEval` panics at Rust `kzg/mod.rs:479` in the same cases); `batchAlpha` |
| 7 | `pairing` | `FinalPairing.yul:79` and the return | — (the verdict) | `DualMSM.check`, `accumulatorOk` |

`Tacc inst ms` says `Stages.run pl ⟨ms, inst⟩ = some true`.

**The `success` flag.** At a cut of the good path, `Rep` contains `Flags V` (`success = 1`,
`r` is the modulus) [elaborated]. Inside a section the flag is an ordinary variable; the
word-level meaning lemmas compose by `semL_append`, and a sub-block that can leave it at 0 gets
no `Refines` statement. Off the good path the flag can be 0 from the PCS section to
`FinalPairing.yul:78`; that is the business of (b), which reasons about an accepting run and
so knows the flag was 1 at `:78`.

`Rep` clauses are of three kinds [elaborated: `VarFr`, `SlotFr`, `Flags`]: a variable or a
memory word holds a canonical scalar; four words are the encoding of a point; a variable
holds a calldata offset or a known address. Every `Rep` also says that the calldata is
`calldataOf g1 ms inst`.

**Part 1 statements**: W0 is `Garbage`. W1..W6 are one `Refines` per stage, W7 a
`RefinesVerdict`:

```lean
theorem refines_i (pl : Plan) (hlink : …) (hP : HonestPrecompiles P product)
    (hE : Eip2537.Holds E.g1 c₂ product) (hc : G1CodecLaws E.g1) :
  Refines (Rep_i pl E ms inst) (Rep_{i+1} pl E ms inst) (stage_i pl)
          (semL pl.ctx env (Oracle.ordinary P) (Blocks.block_i pl))
```

W8 composes W1..W7 with `Refines.comp`, `semL_append` and `Refines.verdict` into `GoodPath`,
and with W0 and `part1_of_halves` into `Part1`.

**Part 2 statements** (tasks V1..V7), in the Reference's order of computation. Each says:
on messages of kinds `K`, the typed stage's output equals the Reference's value at that point
of the run on `msgsWire E ms`.

| Task | Statement in words | Uses |
| --- | --- | --- |
| V1 | the typed challenges and reads are those of `parseTrace` and of the read part of `readAlgebra` | `RustConstants.field`: the width of a truncated challenge. Truncation enters here and in V6 (the `x4` powers). `H` is the contract's hash by `Shell.callState` |
| V2 | if `x` is not in the domain, xⁿ, the Lagrange values and the instance evaluation agree; if it is, the typed stage is `none` and the event `A2Msgs` holds | the only place **A2** enters; `vk.n = 2^k` |
| V3 | the typed accumulator points are the ones `accumulatorOk` decodes | `AccSupported`; the 7 × 56-bit limb layout and the offset enter here and only here |
| V4 | the typed quotient value equals the Reference's partial evaluation **if no lookup denominator is zero**; if one is, `A1Msgs` holds (`linearizeAt` panics; A1 names no site since PLAN §3, decision 114) | the only place **A1** enters; `RustConstants.delta`; the compiler theorem (§8) |
| V5 | the typed MSM terms give the Reference's linearization commitment and queries | the selector fold invariant (SPEC §7.2) |
| V6 | the two points equal `left.eval`, `right.eval` of the Reference's `DualMSM`, and the typed stage is `none` exactly when `multiPrepare` fails | `E.dummyQueries = false`; hypotheses 3 to 5 of §3.1. Sub-statements: V6a `fEval_ref`, V6c `vCalc` (§3.5). No exclusion |
| V7 | the batched pairing check with the accumulator accepts iff both Rust checks accept, **unless the pairing defects cancel** (`PairingCancelsOn`) | the only place **A3** enters; existing `batchedPairingCheck_of_both`, `batched_cancels_both_fail`, `batchedPairingCheck_iff_contract`, `dualMSM_check_iff` |

V8 composes V1..V7 into `Part2Sound` and `Part2Complete`. V2, V4, V7 are case splits with the
event on the other branch (`A2Msgs`, `A1Msgs`, `PairingCancelsOn`, all [elaborated]); the
others are equalities, with `none` matched to a Reference failure.

### 3.5 Two stages stated exactly ([elaborated], `Skeleton/Stages.lean`)

**`f_eval` (trial T2), part 2.**

```lean
def setTerm (points evals : List (Fr p)) (q x3 : Fr p) : Option (Fr p)   -- (q − r(x3)) / ∏ (x3 − pⱼ)
def fEval (sets : List (List (Fr p) × List (Fr p) × Fr p)) (x2 x3 : Fr p) : Option (Fr p)
theorem fEval_ref (pointSets qEvalSets : Array (Array (Fr p))) (qs : List (Fr p)) (x2 x3 : Fr p) :
  (MultiPrepare.fEval pointSets qEvalSets qs x2 x3).toOption =
    fEval (zipSets pointSets qEvalSets qs) x2 x3                           -- task V6a
```

In words: the typed `f_eval` (Lagrange form, Horner in `x2`, last set first) gives the
Reference's value, and is `none` exactly when the Reference fails: sizes differ, two points of
a set are equal, or `x3` is a point. No hypothesis. **Tested** by eleven `#guard` commands over
`Fr 17`: one, two and three points per set, two sets, `x3` equal to a point (both fail), two
equal points (both fail), sizes differing (both fail), no set (both 0). All pass. This is a
test on small cases, not a proof.

Part 1 of `f_eval` is not stated exactly: its builder does not exist in the library
(`Ir/Blocks/Opening.lean` has only the `x4` block and the `scalar_inv` call site;
`test/nightfall/PcsPieces.lean` is empty). Its statement is `Refines` from "the point sets,
evaluations, `x2`, `x3` are canonical in their regions" to `SlotFr σ "fEval" 0 v`, with the
typed function `fEval` above. The first step of trial T2 is to write it against the builder
of package F.

**`v` (the `x4` block), both parts.** The typed stage is the Reference's own function:

```lean
def vStage (trunc : Bool) (fc) (a : VIn) : Option (Fr r) :=
  (MultiPrepare.vCalc { Features.solidity with truncatedChallenges := trunc } fc
     a.qEvals a.fEval a.x4).toOption
theorem refines_v (C env ω) (nSets fA : Nat) (trunc : Bool) (hn : 0 < nSets) :
  Refines (RepVIn trunc nSets env.calldata) RepVOut (vStage trunc frFc)
          (semL C env ω (toACodeL (x4BlockPC nSets trunc fA)))             -- task W6c
```

`RepVIn`: the flags; `x4` canonical in its variable and below 2¹²⁸ when truncated; `f_eval`
canonical in `fEval[0]`; the `nSets` evaluations canonical calldata words at `Q_EVAL_CPTR`.
`RepVOut`: the flags and `v` canonical. Part 2 is the definition itself, so this stage has no
V-task. Pattern for the proof: `x4_sem`, `vFin_toNat`, `powE_toNat`, and a lemma that the low
128 bits of a word are `truncate 255` of its field element. Not tested on a concrete store.

## 4. Review points and trials

As PLAN §7.1 fixes them (decisions 63 and 66); only R4 stops the work.

| Point | Reached when | Where it sits in §9 |
| --- | --- | --- |
| R1 | milestone M3 (the deployed contract printed and checked); this skeleton is reported with it | before step 2 of the block packages; the P-, S-, L- and X-tasks do not wait for it |
| R2 | trial T1 is proved | after Q3; Q4 and Q5 build on it |
| R3 | trial T2 is proved | after the `f_eval` part of W6 and V6a; the other W- and V-tasks build on it |
| R4 | statement file, exclusions and trusted assumptions final | before AP and M1. It carries: F1, the `PrintedText` form, the new `Supported` conjuncts, the hypotheses of §3.1 |

- **Trial T1** is task Q3 (expression lowering, without folding, limb recognition or
  `modarith7`), on Q1 and Q2.
- **Trial T2** is `fEval_ref` (V6a, stated and tested, §3.5) and part 1 of `f_eval` against
  the builder of package F. It also fixes how `Refines` handles a section that reverts
  directly.

## 5. `Plan.build`

### 5.1 The records ([elaborated], `Skeleton/Plan.lean`; the bodies are porting tasks)

```lean
inductive PlanError
  | profile | noAdvice | instanceShape | rotatedInstance | accumulator | domain
  | unqueriedAdvice | lookupShape | duplicateQuery
  | thetaWindow (which : String) (need cap : Nat) | rotations
  | operandWidth (what : String) | compilerForm (what : String) | selectorFold
  | memoryBound | payloadSize

structure ProtocolPlan where           -- no address. Rust protocol/mod.rs
  k : Nat;  numAdvicePerPhase : List Nat;  numFixed numPermSets numLookups : Nat
  lookupHelpers : List Nat;  numTrash numQuotientLimbs numEvals : Nat
  schedule : List WireSlot             -- the K of §3
  algebraCut : Nat                     -- the k₁ of §3
  rotations : List Int
structure ProofLayout where            -- abi/proof.rs:122-245
  proofCptr evalCptr fComCptr qEvalCptr piCptr numInstanceCptr instanceCptr proofLen : Nat
structure OpeningPlan where            -- kzg/mod.rs; memory_requirements :741-780
  pointSets commitments : List (List Nat)
  rotPointWords x1PowerWords qComWords qEvalSetWords : Nat
inductive Loc | eval (i : Nat) | challenge (name : String) | scratch (i : Nat) | state (i : Nat)
structure QuotientPlan where           -- quotient.rs:361-461, :1901-1926
  programLen : Nat;  constants : List Nat
  scratchWords stackWords stateWords : Nat;  selectorBuckets : List Nat
structure MemoryDemand where           -- VerifierMemoryLayoutConfig, layout/memory.rs:555-573
  transcriptWords numInstances quotientStateWords quotientStackWords accMsmTerms : Nat
  pcs : OpeningPlan;  payloadWords : Nat
structure Plan where
  input : GenInput;  protocol : ProtocolPlan;  proof : ProofLayout;  opening : OpeningPlan
  quotient : QuotientPlan;  payload : List UInt8;  layout : Layout;  shortAddrs : Bool
```

Interfaces (signatures elaborated, bodies `sorry`):

```lean
def ProtocolPlan.build (I : GenInput) : Except PlanError ProtocolPlan                      -- P1
def ProofLayout.build (pp : ProtocolPlan) (ni : Nat) : ProofLayout                         -- P2
def OpeningPlan.build (I : GenInput) (pp : ProtocolPlan) : Except PlanError OpeningPlan    -- P3
def QuotientPlan.build (I : GenInput) (pp : ProtocolPlan) : Except PlanError QuotientPlan  -- P4
def vkMptr (lowBase : Nat) (d : MemoryDemand) : Nat                                        -- P5
def memoryLayout (lowBase : Nat) (d : MemoryDemand) (payload : List UInt8) : Except PlanError Layout
def Loc.addr (L : Layout) : Loc → Nat                                                      -- P5
def Plan.build (I : GenInput) : Except PlanError Plan                                      -- P6
```

The named addresses the block builders take (`theta_mptr`, `x_mptr`, `f_com_mptr`, …; 60
fields of `VerifierMemoryLayout`, `layout/memory.rs:417-492`) are not fields of `Plan`: they
are region names of `Layout`, as the existing builders already take them. P5 produces the
`Layout` and one lemma per region the triples need.

**`QuotientPlan` and the port in progress.** The other session is porting the bytecode path
(`Midfall/Gen/Plan/Quotient/{Affine,Shapes,Modarith,Fold,Program}.lean`); those files were not
read in this pass. `QuotientPlan` lists what the rest of the planner needs from that port. The
instruction list (with `Loc` operands, or addresses) is that port's type and is added as a
field. If the port takes addresses as input, nothing here breaks: `Plan.build` then calls it
after the layout, and §7's lemma becomes "its length does not depend on the addresses, under
the two conditions".

### 5.2 What each part ports

| Part | Rust | Rust lines (generator inventory §14) | Lean estimate |
| --- | --- | --- | --- |
| Input checks, error mapping | `api.rs:557-597` and callers | ~900 | 350 |
| `ProtocolPlan` | `protocol/mod.rs`, validate `:685-910` | ~1,830 | 900 |
| `ProofLayout` | `abi/proof.rs:122-245` | ~390 | 250 |
| `OpeningPlan` | `kzg/mod.rs` (`intermediate_sets`, `num_point_sets :437`, `memory_requirements :741-780`) | ~1,780 | 1,300 |
| `QuotientPlan` (started) | `quotient.rs:145-191, :361-461, :1901-1926`; `quotient_numerator/vm/mod.rs` | ~3,300 + ~3,700 | 2,300 + 2,500 |
| Memory | `layout/memory.rs:581-939` (`new`), `:942-1026` (`validate`), `vk.rs:395-425` | ~2,300 | 1,200 |
| Key payload | `vk.rs:182-304` | ~450 | 250 |
| `Plan.build`, invariants | `plan.rs:105-170`, `:241-307`, `:311-388` | ~290 | 150 |

`plan.rs:241-388` (`validate_generator_invariants`, `validate_quotient_selector_fold`) are not
ported as proofs: each check becomes a `PlanError` or a field of `GenFacts` that a checking
pass establishes.

### 5.3 What the algebra reads from `gen` [sketch]

`GenFacts` (§2) does not mention the plan: the lowering theorems need only what the check
establishes. The algebra needs to know which code it is, from a second record proved by
unfolding `gen` (task G2):

```lean
structure PlanFacts (I : GenInput) (A : Artifacts) (pl : Plan) : Prop where
  built   : Plan.build I = .ok pl
  code    : A.code = Blocks.main pl
  head    : A.headCode = Blocks.head pl
  ctx     : A.ctx = ⟨pl.layout, Blocks.helpers pl⟩
  payload : A.payload = pl.payload
```

## 6. `Supported`

Existing conjuncts (fact, `Spec/Supported.lean`): `inV1`, `advice`, `instanceColumns = 2`,
`instanceQueriesCur`, `domain`, `accumulator`. Proposed additions, each a refusal of
`Plan.build` turned into a hypothesis.

| Conjunct | Statement | Source | Why needed | Status |
| --- | --- | --- | --- | --- |
| `adviceQueried` | every advice column has a query | SPEC §11; `protocol/mod.rs` validate | evaluations are indexed by query | settled |
| `noVirtualSelectors` | the key has no virtual selector | SPEC §11 | no compiler form | settled |
| `lookupShape` | lookup rotations are 0 or 1; chunks non-empty; no simple selector in lookup or trash expressions | SPEC §11; compiler inventory §10.5 | lookup block; the site of A1 | settled |
| `noDuplicateQuery` | no (column, rotation) queried twice | SPEC §11 | opening plan | settled |
| `pointSetsFixed` | `PointSetsFixed` (PLAN §3 decision 76): at `x = 0` the number of point sets is the usual one, or the grouping fails | Rust groups points by value (`kzg/utils.rs:46-65`) | at `x = 0` the Reference would merge point sets and read another schedule; `Algebra` would fail | technical choice of the coordinator; **check on the corpus in C0** (`shape-1` looks single-rotation; all others have a lookup or a permutation) |
| `rotationsDistinct` | rotations distinct modulo `2^k` (§3.1, 3) | same | points distinct for `x ≠ 0` | new; holds when `2^k` exceeds the rotation span; check in C0 |
| `rotationCap` | at most 28 distinct rotations | `layout/memory.rs:1000` | theta window | settled |
| `commitmentCap` | at most 65 commitments in one point set | `:1006`, `:1012` | theta window | settled |
| `evalCap` | at most 56 evaluations over all sets | `:1018` | theta window | settled |
| `twoNegative` | at least two negative rotations | SPEC §11 | the opening's loop shape | SPEC says so; **check against the `shape-*` circuits in C0**, several of which have one point set |
| `degree` | `cs.degree() ≥ 3` and equals `vk.csDegree` | compiler inventory §10.5 | number of quotient limbs | settled |
| `wellFormedKey` | array sizes of the key match its counts | `Supported` docstring | every index of the planner is in range | **open**: no such predicate exists in `Reference`; P1 writes it as the list of size equalities it uses |
| `selectorRange` | selector index ≤ 255, gap ≤ 65535 | SPEC §11; `vm/mod.rs:1149` | `fold_selector` operands | settled |
| `constSlots` | fewer than 256 constants | `vm/mod.rs:1567-1576` (wider slot form exists in Rust) | only the `u8` forms are proved | settled; narrower than Rust |
| `provedForms` | the key's expressions use only proved compiler forms | decisions 49, 50, 65 | refusals of the compiler | content: §8.3. Stated by a decidable function `Compile.formsOk I` of the constraint system |
| `shortAddrs` | every address the quotient code names is in `[0x100, 0x10000)` | §7 | `u16` operands; no fixed point | technical choice; **narrower than Rust**, which has a `u32` form. Stated on sizes (§7) |
| `memoryBound` | the highest address is below 2³²; for `raised`, the low regions fit | `Layout.bounded`; SPEC §9.1 | `Layout` cannot be built otherwise | mostly implied by `shortAddrs`; the calldata-sized transcript buffer is bounded through `ni` and the proof length |
| `payloadSize` | the key's runtime is at most 24,576 bytes (EIP-170) | not in SPEC §11 | without it `Coverage` promises a key contract that cannot be deployed, and `Linked` is unsatisfiable for it | accepted as a technical choice; the largest recorded key runtime is `0x42a1` bytes (coordinator's figure) |

**How much it may shrink** (decision 65, settled): `Supported` contains Nightfall and every
corpus circuit in the v1 profile. A form one of them uses is proved; a form none uses may be
refused with a named error and is listed as a known limit. Going below needs the user.

**Honesty of the fallback.** `provedForms` and `shortAddrs` are the two conjuncts that could
hide "the generator succeeds" inside the hypothesis. The rule for both: the conjunct is a
decidable function of the constraint system and of counts, defined without calling
`Plan.build`; and `Supported` has a Boolean mirror `Supported.check : GenInput → Bool` with
`check I = true → Supported I` proved (task C0) and run on every corpus input (§8.4).

## 7. Fixed points

### 7.1 Facts (Rust, this worktree)

- `generate_vk` (`vk.rs:182-304`) loops at most 8 times over the reserved (constant words,
  program words): it rebuilds the layout, recompiles, and stops when the candidate fits.
- `meta_data_for_stable_static_layout` (`vk.rs:363-379`) loops at most 3 times over `vk_mptr`,
  which depends on the metadata only through `n_dummy` and the number of point sets
  (`kzg/mod.rs:437-439`).
- **Operand width.** `emit_mem_literal` (`quotient_numerator/vm/mod.rs:1579-1587`) emits
  `PUSH_MEM_U16` when the address fits 16 bits and `PUSH_MEM_LITERAL` with a `u32` otherwise.
  The fused shapes take an address only if it fits (`u16::try_from(ptr).ok()?` at `:1616`,
  `:2905`, `:2966`, `:3484`). So **Rust does not refuse a wide address**: it changes opcode,
  length and shape.
- **The choice of native gates** (`quotient.rs:464-593`). For each candidate gate it compares
  `vm_bytes` and `vm_gas` (the gate compiled alone, `:641-648`) with `native_bytes` and
  `native_gas` (`:478-495`). `native_bytes` is the length of the gate's Yul text
  (`yul_block_source_bytes`, `:618-620`) built by `native_identity_estimate_block` (`:596-616`)
  from `identity.lines`, with fixed scratch addresses `0x1000`, `0x2000`, `0x2020`, `0x2040`.
  `identity.lines` comes from `quotient_identity_parts(meta, data)` (`:739`), and `data` holds
  the addresses. `native_gas` counts occurrences of `mload(`, `addmod(`, … (`:622-641`) and
  reads no address. Addresses are printed by `fmt_hex` (`encoding/mod.rs:625-632`) with an
  **even number of hex digits**: the text's length changes at `0x100` and `0x10000`, not at
  `0x1000`.
- **Order of calls.** In Rust the layout exists before the choice: `quotient_program_plan`
  takes `data`. So the choice does see addresses, through text length and through operand
  width.
- **Recorded outputs** (measured in this pass over `corpus/pin-outputs`): in the 23 extracted
  programs every memory operand is a `u16` form; the opcodes that occur are `add`,
  `add_const_u8`, `add_mem_u16`, `add_mul_const_u8_mem_u16`, `add_mul_mem_mem`, `fold_main`,
  `fold_selector`, `lin7`, `modarith7`, `mul`, `mul_const_u8`, `mul_mem_u16`,
  `native_identity`, `native_lookup`, `native_permutation`, `neg`, `push_const_u8`,
  `push_mem_u16`, `run_add_mul_mem_mem_const_u8`; no `u16` constant slot, `u32` or token
  operand, and no separate `bilin7`. The largest operand is `0x8b40` (`ivc-decider`), then
  `0x7b40` (`ethereum-signature`). In all 34 recorded `Halo2Verifier.sol`, of 3,598
  `mload(0x…)` / `calldataload(0x…)` literals, 3,530 have four digits and 68 have two; 68 is
  two per file, which matches the two reads of the head guard (`0x04`, `0x24`), but the 68
  were not listed one by one. The other session reports `0xd3e0` as the largest named address
  in a recorded verifier.

### 7.2 Answer (judgement, from the facts above)

The no-fixed-point claim holds **under two conditions, both checked by `Plan.build`**:

- (W) every address the quotient program takes as an operand is below `0x10000`;
- (D) every address or calldata offset that appears in the text of an identity is in
  `[0x100, 0x10000)`, so it prints with four hex digits.

Under (W) and (D), the compiled length of every identity, the length of every native text
and every shape decision are the same for all layouts. The choice of native gates, the
program's length and the constants are then functions of the constraint system and the
protocol plan alone. `vk_mptr` is a closed form of the sizes (`n_dummy = 0` in v1; the point
sets depend on the queries only, to confirm in P3). Lean computes: quotient plan (symbolic
operands, each printed as four digits) → demand → layout → resolve → **check (W) and (D)** on
the resolved program and texts.

- **When a check fails:** `PlanError.operandWidth` naming the address. The Rust generator
  would have succeeded with wider forms, so this is a narrowing of the class, permitted by
  decision 65 because no corpus circuit is near it: the margin is `0xffff − 0x8b40` = 29,887
  bytes above the largest recorded program operand (`ivc-decider` uses 54 % of the range), and
  `0xd3e0` for the largest named address leaves 11,295 bytes. A circuit about 1.2 times
  Nightfall's memory in the high regions would be refused. The lower bound `0x100` holds for
  memory in both layouts (`pin` starts at `0x80`, but the first regions hold the transcript,
  not evaluations; to confirm in P5) and for calldata offsets of evaluations as soon as two
  commitments precede them.
- **For `Supported`:** `shortAddrs` is (W) and (D) stated on sizes, as `highEnd I ≤ 0x10000`
  where `highEnd` is the closed form of the layout's end computed from `MemoryDemand`. It does
  not call the compiler with addresses. Coverage lemma: `Supported I → the checks pass`.
- **`raised`:** the low regions move from `0x80` to `0x1000`; four digits are kept. (D) is the
  same condition.
- **Corrected by task P0 (2026-12-22; PLAN §3 decision 80): there is another dependence.** The
  compiler also sorts by address and tests whether addresses are 32 bytes apart. (W) and (D) are
  not enough: with the evaluations 64 bytes apart, all inside the range, `hybrid-mt`'s program
  grows from 605 to 715 bytes. What is enough: (W), (D), and all evaluations and challenges
  moving by one common distance, which every layout of ours does. The fallback below was taken
  as well: `Plan.build` compiles again with the final addresses and compares.
- **Status before P0: assumed, with a check.** What is checked: the Rust lines above; the recorded
  programs and texts. What is assumed until tested: that text length and operand width are
  the only ways the compiler reads an address value. Task P0 confirms it by listing every
  comparison on an address in `quotient.rs` and `quotient_numerator/`; the port's byte
  comparison on the 23 circuits tests it. If P0 finds another dependence, the fallback is a
  second round: compile with the layout, recompute the demand, and require equality (a check
  with the same named error, not a loop and not a proof about convergence).
- **Other choices made from text or length**: text-keyed sharing of subexpressions is equality
  of texts, which an injective resolution preserves; the first four gates stay inline
  (`config.rs:12`), by count; at most four native gates (`config.rs:19`). The knapsack rounds
  byte budgets to 32-byte units (`quotient.rs:534-535`), so it is sensitive to any length
  change, which is why (D) must be exact and not approximate.

The Rust loops then need no proof: the byte comparison shows that Lean's one pass gives the
bytes Rust's loop ends on, for the corpus. Byte identity is tested, not proved (fixed rule).

## 8. The quotient compiler and the must-prove list

### 8.1 Statement shape (trial T1) [sketch]

Per pass, as ADR 0008. The end statement the algebra uses in V4:

```lean
theorem compile_sound (pl : Plan) (σ : Store) (hrep : RepQ pl E ch lg σ) :
  toFr ((Qvm.run (pl.quotient.resolve pl.layout) σ) (slot "quotient_eval" 0)) =
    Typed.quotientValue pl ch lg
```

Trial T1 is this statement for one gate: `Qvm.run` of the instructions emitted for an
`Expression` equals `Expression.eval` on the represented evaluations. Pattern to copy:
`Meaning/Quotient/Run.lean` (`iter_sem`, `loop_sem`, `block_sem`), `Ma7Sem.lean`.

### 8.2 What each v1 corpus circuit uses (facts)

Read from `corpus/pin-outputs/<circuit>/quotient_program.txt`, `generator_config.json`,
`proof_evaluation_counts.json` and `Halo2Verifier.sol`. All corpus outputs are the `pin`
layout with a separate key and inline quotient. "Base 11" is the opcode set of the deployed
contract: `push_mem_u16` 05, `add` 06, `neg` 08, `fold_selector` 0b, `mul_const_u8` 0d,
`add_mem_u16` 10, `mul_mem_u16` 11, `native_permutation` 19, `native_identity` 1b,
`native_lookup` 1f, `modarith7` 21.

| Circuit | Opcodes beyond the base 11 | `modarith7` flags; groups | Accumulator, instances | Other |
| --- | --- | --- | --- | --- |
| **Nightfall** (`ivc-decider--acc-point-pair` has its configuration and program shape) | none | 2, 3; lin, row, mem, prod | point pair, 19 | `q_pow5`; 5 point sets; trash; 6 permutation sets; program 4,559 bytes, 178 constants |
| `ivc-decider`, `--acc-none` | none | same | point and scalar / none, 16 | same program |
| `poseidon`, `membership` | none (no `modarith7`) | — | none | `q_pow5`; 3 point sets |
| `poseidon--no-truncated-challenges` | none | — | none | challenges not truncated |
| `native-gadget`, `rsa-signature` | none (three native opcodes only) | — | none; 1 / 22 | no trash |
| `hybrid-mt` | 09 `push_const_u8`, 13 `add_mul_const_u8_mem_u16`, 1c `lin7` | 0; lin, mem | none | `q_pow5` |
| `sha-preimage` | 09, 13, 1c | 0; lin, mem | none, 32 | no trash |
| `ecc-ops`, `schnorr-sig` | 07 `mul`, 09, 0c `add_const_u8`, 14 `add_mul_mem_mem` | 1, 3; mem, prod | none | `q_pow5` |
| `bitcoin-signature` | 09, 0c, 13, 15 `run_add_mul_mem_mem_const_u8`, 1c | 0, 2, 3; lin, mem, prod | none, 37 | |
| `ethereum-signature` | 09, 0a `fold_main`, 0c, 13, 14, 1c | 1, 2, 3; lin, mem, prod | none, 37 | 12 lookup accumulators, 5 point sets |
| `shape-1` … `shape-7` | none (0 to 2 native opcodes) | — | none | 1 or 2 point sets; no permutation in `shape-1`, `-3`, `-4` |
| `public-words-*` (4) | none (empty program) | — | none / pair / point and scalar, with and without fixed tail | 1 point set |

No corpus circuit uses the `pair` group of `modarith7`. The 23 inputs read by
`test/corpus/Corpus.lean` were not compared name by name with this table.

### 8.3 Must-prove list, Nightfall first

**For Nightfall** ("just nightfall (block size 8)" comes first):

- the base 11 opcodes (interpreter: done, decision 60); `modarith7` with flags 2 and 3 and
  the groups lin, row, mem, prod; the compiler passes that emit them;
- the `q_pow5` native body; trash; lookups with helpers; 5 point sets; 6 permutation sets;
- the point-pair accumulator; truncated challenges; `pin`, and `raised` (no corpus output has
  it: it is Lean's own, tested by the check, not by bytes).

**Needed only by other corpus circuits** (estimates; interpreter arm, compiler emission
lemma and builder text comparison counted together):

| Item | Circuits | Estimated proof lines |
| --- | --- | --- |
| 8 opcodes: 07, 09, 0a, 0c, 13, 14, 15, 1c | hybrid-mt, sha-preimage, ecc-ops, schnorr-sig, bitcoin-signature, ethereum-signature | 8 × ~350 ≈ 2,800 |
| `modarith7` flags 0 and 1 | the same six | ~400 |
| point-and-scalar accumulator, with and without fixed tail | ivc-decider, two public-words | ~1,200 |
| no accumulator | most | ~100 |
| untruncated challenges | poseidon--no-truncated-challenges | ~150 |
| degenerate shapes: empty program, no permutation, no lookup, one point set | shape-*, public-words-* | ~600, mostly loop lemmas at zero iterations |

Judgement: the other circuits cost about 5,000 proof lines beyond Nightfall, more than half
of it the eight opcodes. That is the cost of this part of decision 65. The degenerate shapes
are cheap and find real faults (loops with zero iterations).

**Known limits, refused with `compilerForm` or `operandWidth`** (no corpus circuit uses
them): `u16` constant slots, `u32` and token memory operands, `bilin7` as a separate
instruction, the `pair` group, `run_add_mul_const_u8_mem_u16`, `pow5` as an opcode, external
quotient, embedded key, the two fewer-point-set switches, the single-h-commitment switch.

### 8.4 Membership tests

Per circuit, in the `midfall-corpus` target (`test/corpus/Corpus.lean` reads each directory
into a `GenInput`):

1. `Supported.check I = true` (C0).
2. `Plan.build I` returns `.ok` (after P6).
3. Program bytes and constants equal `quotient_program.hex`, `quotient_constants.json`;
   later both `.sol` files, byte for byte.

Test 1 failing with 2 passing means `Supported` is too narrow: decision 65 is violated. Test 2
failing with 1 passing is a counterexample to `Coverage`.

**Nightfall.** The corpus has Nightfall's configuration on a 16-instance circuit
(`ivc-decider--acc-point-pair`; MANIFEST: a text sample, not a usable verifier). Test 1 on it
checks every conjunct that does not read the real key. Waiting for the fixture export:
`vk.json`, `cs.json`, `params.json` of the deployed key (block size 8) from the corpus helper
at the pin; then tests 1 to 3 on the real input and the comparison with the deployed files.
Until then Nightfall's membership rests on the deployed text comparison (decision 61).

## 9. Tasks

Columns: **In** inputs and dependencies; **Copy** the pattern to follow; **Size** estimated
lines; **Done when** the acceptance test. For every task: *if the statement is false or cannot
be proved as written, stop, write the counterexample or the missing fact in PLAN §3 as a
finding, and do not weaken the statement or add a hypothesis without that record.* A new
assumption or a change to `Statements.lean` goes to the user.

### 9.1 Order

```
P0 ─┬─ P1 ─┬─ P2 ─────────────┐
    │      ├─ P3 ─────────────┤
    │      └─ P4 (started) ───┼─ P5 ─ P6 ─ C0 ─ C1 ─ C2 ──────────────┐
S1, S3 (started)  S2 (started; F1)                                    │
Q1 ─ Q2 ─ Q3 [trial T1] ─ R2 ─ Q4 ─ V4 ──────┐                        │
W6/V6a f_eval [trial T2] ─── R3 ──────────── ┤   ── R1 at M3
L0 ─ L2 ─ L1 ─ L3, L4                        │
W0..W7 (parallel, after P6) ─ W8 ────────────┼─ R4 (stop) ─ AP
V1..V7 (parallel, after S1) ─ V8 ────────────┘     │
X1 ─ X2 ─ X3                                       │
G1, G2 (after P6 and the builders) ────────────────┴─ M1
```

Parallel from the start: P0, S1..S3, Q1, L0, X1 and the two trials. After P6: all W-tasks and
C-tasks. V-tasks need only S1 and the stage definitions. Inside Q, W and V: Nightfall's forms
first, the second table of §8.3 last (Q5 and the marked parts of W3, V3, V1).

### 9.2 Planner and coverage

| Id | Task | In | Copy | Size | Done when |
| --- | --- | --- | --- | --- | --- |
| P0 | the measurements of §7.2 | Rust, corpus | — | report | every comparison on an address in the compiler is listed; (W) and (D) confirmed or the fallback chosen |
| P1 | `ProtocolPlan.build`, `wellFormedKey` | `protocol/mod.rs` | `Reference/Exec/Query.lean` for orders | 900 | counts equal `proof_evaluation_counts.json` on all corpus inputs; `schedule.length` equals the message count of the conformance bundles |
| P2 | `ProofLayout.build` | P1; `abi/proof.rs` | `RepackedProofLayoutPlan` in `Calldata/Codec.lean` | 250 | offsets equal the constants printed in each corpus `.sol` |
| P3 | `OpeningPlan.build` | P1; `kzg/mod.rs` | `Reference/Exec/Kzg/MultiOpen.lean` | 1,300 | point-set counts equal the corpus; a synthetic 29-rotation input is refused; `intermediate_sets` reads no address (stated in the file) |
| P4 | `QuotientPlan.build` (**definitions started in the other session**) | P1 | that session's files | 2,300 + 2,500 | program and constants bytes equal on all corpus inputs |
| P5 | `vkMptr`, `memoryLayout`, `Loc.addr` | P2..P4; `layout/memory.rs`, `vk.rs:395-425` | `Ir/Layout.lean`, `Layout.entryD` | 1,200 | `VK_MPTR` and every printed address equal on all corpus inputs. Pitfall: regions are phase-scoped and may overlap (the transcript buffer is dead once algebra starts); `Layout` allows it by naming; do not add a global disjointness check |
| P6 | `Plan.build`, payload, checks (W), (D) | P1..P5; `plan.rs`, `vk.rs:182-304` | — | 400 | the key contract's bytes equal on all corpus inputs |
| C0 | `Supported` conjuncts, `Supported.check`, `check_sound` | P1 | `Spec/Supported.lean` | 400 | test 1 of §8.4 passes on the corpus, with `pointSetsFixed`, `rotationsDistinct` and `twoNegative` reported per circuit; the statement-hash change is recorded as approved |
| C1 | `plan_total : Supported I → ∃ pl, Plan.build I = .ok pl` | P6, C0 | one lemma per part, by cases on its refusals | 1,500 | no `sorry`; a table in the file matches every `PlanError` constructor to a conjunct |
| C2 | `assemble_total : Supported I → Plan.build I = .ok pl → ∃ A, assemble H I pl = .ok A` | C1, builders | `Proofs/Coverage/Blocks/*`, `Triples.lean`, `Frame.lean` | 3,000 | no `sorry`; each block's triple hypothesis is discharged from a lemma of P5 |

C2 is the largest coverage task and the likeliest to find a false hypothesis. Its first step:
list, for each existing acceptance triple, its layout hypothesis and the lemma of P5 that
gives it. A hypothesis with no source is a finding.

### 9.3 Schedule, shell, assembly

| Id | Task | In | Copy | Size | Done when |
| --- | --- | --- | --- | --- | --- |
| S1 | `SchedRead` for `K := pp.schedule`, under the five hypotheses of §3.1; `ReadKindsDetermined` (**started**) | the schedule's definition | `TranscriptLog.lean` (`pres_prepare`, `logDispatch_recorded`, `decodeRust_eq_mapM`) | 800 | the statement of `Skeleton/Algebra.lean`, unchanged |
| S2 | `SchedWire` (**started**; needs F1's law as a hypothesis) | S1 | `msgsWire_eq_of_readMsgs`, `prepareMsgs_eq_run` | 300 | same |
| S3 | `SchedPrefix`, `ReadKindsPrefix`, `PrefixRunDetermined` (**started**) | S1 | `prepare_split`, `runUpToAlgebra` | 500 | same; the two sanity theorems lose their hypotheses |
| L0 | `DecoderOk` | — | `Shell.abiDecodeVerifyProof` | 60 | `#guard` on one accepted and three rejected calldatas |
| L2 | the `decoder` field, for the shape-check builder | its meaning lemma | `Examples/Slice.lean` (`slMean_returned_iff`) | 400 | no `sorry` |
| L1 | `shell_lowering` | L0 | `Examples/Slice.lean` (`slP_returns_iff`), `Block.lean` | 900 | the statement of `Skeleton/Main.lean` |
| L3 | `shell_failure_monotone` | L1's walk | `failure_monotone_of_check_any` | 400 | same |
| L4 | `guard_rejects` | — | `Examples` (`guard_erase`) | 80 | same |
| G1 (done, `Midfall/Proofs/Main.lean`; without the lint field, PLAN decision 84) | `gen_facts : gen H I = .ok A → GenFacts I A` | `gen` written | unfold `gen`; each field is the success of a pass | 300 | no `sorry` |
| G2 | `plan_facts` | same | same | 200 | no `sorry` |
| M1 | `Main.lean`: `main_all` instantiated | all | `Skeleton/Main.lean` | 100 | the gates of §14 |

### 9.4 Compiler (Q), words (W), typed against the Reference (V), text (X)

| Id | Task | In | Copy | Size | Done when |
| --- | --- | --- | --- | --- | --- |
| Q1 | `Expr`, `Affine`: normal forms and their evaluation lemmas | P4's definitions | compiler inventory §10.2, §10.3 | 900 | per pass: evaluation preserved |
| Q2 | `Shapes`, `Consts`, `Emit` for the base 11 | Q1 | `Meaning/Quotient/Run.lean` | 1,500 | same |
| Q3 | **trial T1**: `Qvm.run (emit e) = eval e` on Nightfall's forms | Q2 | `iter_sem`, `block_sem` | 600 | §8.1 for one gate, then all gates |
| Q4 | `Modarith`, `Fold`, `Choice`, the four `Blocks/Quotient/*`, certificate | Q3 | `Ma7Sem.lean` | 2,700 | `compile_sound` |
| Q5 | the eight further opcodes, flags 0 and 1 (**other corpus circuits only**) | Q4 | Q2 | ~3,200 | same statement, wider `formsOk` |
| W0 | `Garbage` (§3.4): first the table of which call validates each point | P6, G2 | word-level meaning lemmas of the shape, transcript and MSM blocks | 1,200 | the statement of `Skeleton/Stages.lean`; a point no call validates is reported as a finding |
| W1..W7 | `refines_i` per stage of §3.4 (W6 is `finish`; W6c `refines_v` is stated) | P6, G2, the stage's definition | the block's meaning lemma; `Refines`; `Skeleton/Stages.lean` | 300 to 900 each, ~4,500 | the statement of §3.4; for the `v` block, of §3.5 |
| W8 | `GoodPath`, then `Part1` by `part1_of_halves` | W0..W7 | `Refines.comp`, `Refines.verdict`, `semL_append` | 400 | the statement of `Skeleton/Algebra.lean` |
| V1..V7 | part 2 per stage (V6a `fEval_ref` is stated and tested) | S1, stage definitions | `Spec/Exclusions.lean` (V7); `Reference` lemmas | 400 to 1,500 each, ~6,000 | the statement of §3.4; for `f_eval`, of §3.5 |
| V8 | `Part2Sound`, `Part2Complete` | V1..V7 | — | 300 | the statements of `Skeleton/Algebra.lean` |
| AP | `AlgebraParts gen` | S1..S3, W8, V8, R4 | `Skeleton/Algebra.lean` | 100 | `algebra_of_parts` applies |
| X1 (done) | `Tok`, `readVerifier`, `tokensOf` | approval of §10 | `Gen/Print.lean` | 180 | tokens of the deployed file equal tokens of the Lean tree (a test) |
| X2 (done) | `readKey` | — | `vk.rs:182-304` | 40 | on the corpus key contracts |
| X3 (done, `Midfall/Proofs/Text/Stage.lean`; PLAN decision 88) | `PrintedText gen` | X1, X2, G1 | `Proofs/Text/Link.lean` (`toAstL_toCstL`) | 900 | the statement of §10 |

The stage functions (about 600 lines in all; `fEval`, `setTerm` and `vStage` exist) are
written by the proof architect with the first W-task of each stage: part 1 and part 2 must
agree on them, so they are not left to two agents separately.

## 10. Printed text (candidate B approved; decisions 59 and 75)

**The gap** (fact): no statement mentions `A.verifierSol` or `A.vkSol`.

**Two candidates**, both [elaborated] in `Skeleton/Text.lean`.

*Candidate A (as decision 59 words it).* A parser of the Yul subset; the statement says that
parsing the two assembly bodies gives `A.headGuard` and `A.main`.

*Candidate B (recommended).* No parser. A tokeniser of the text and a canonical token printer
of the tree; the statement says the token streams are equal:

```lean
inductive Tok | ident (s : String) | num (n : Nat) | punct (c : Char)
structure Frame where consts : List (String × Nat);  head main : List Tok
def readVerifier (text : String) : Option Frame        -- trusted, ~120 lines
def tokensOf (b : Block EVM.Op) : List Tok              -- trusted, ~60 lines
def readKey (text : String) : Option (List UInt8)       -- trusted, ~40 lines

def PrintedText (gen : Generator) : Prop :=
  ∀ H I A, gen H I = .ok A →
    (∃ fr, readVerifier A.verifierSol = some fr ∧
       fr.head = tokensOf A.headGuard ∧ fr.main = tokensOf A.main) ∧
    readKey A.vkSol = some A.payload
```

In words: for every output, the verifier's text is the fixed shell text around two assembly
blocks whose tokens, after each constant's name is replaced by its value, are exactly the
tokens of the two verified trees; and the key contract's text carries exactly the verified
payload.

**Why B.** `printedTextA_of_B` [elaborated, derived] shows A is B plus "the parser inverts
the canonical tokens". So A costs strictly more proof, and puts a parser (about 250 lines with
its termination argument) among what a reviewer reads; B puts there a tokeniser and a 60-line
structural printer. The trust is of the same kind: in both, a reviewer must believe that a
small Lean function reads Yul text as solc does. B's own risk is two different trees with the
same canonical tokens; `tokensOf` writes every bracket and comma, so this is the unambiguity
of Yul's grammar, and it can be closed later by proving `tokensOf` injective (about 300 lines,
not needed for v1; done since, `tokensOf_inj` in `Midfall/Proofs/Text/Unique.lean`, PLAN decision
106). Judgement: B is the cheaper way with the same trust. The comparison with
solc's own parser stays as a test in both.

**The points decision 59 asked to settle.**

- *Constants.* `readVerifier` collects the declarations `uint256 internal constant NAME =
  <one number literal>;` and replaces, in the two bodies, each identifier token that is a
  constant's name by `num value`. It returns `none` if a value is not a single number literal
  or a name is declared twice. To check in X1: that no template declares a constant by an
  expression.
- *The Solidity text around the blocks.* Compared character for character with the fixed
  shell text (pragma, contract header, the getter, the signature of `verifyProof`, the two
  `assembly` openers, the tail), with holes only for the contract's name and the constants'
  values. That this fixed text compiles to `Shell.runtime` is the shell model's assumption
  (SPEC §12), already on the trusted list; the statement adds nothing to it.
- *Side conditions and who checks them.* (1) A comment has no line break: by construction of
  `Trivia.line`, proved in X3. (2) No identifier is a Yul keyword or a built-in's name, and
  (3) no variable or helper has a constant's name: the lint pass of `gen` (`Ir/Lint.lean`)
  returns an error otherwise, so both become a field `GenFacts.lint` (added in G1). (4) A
  number format prints a text that reads back as the value: a lemma on `NumFmt.show` in X3.
  The reader refuses string literals, `hex"…"`, block comments and whatever else it does not
  know.
- *The key contract.* Yes: `readKey A.vkSol = some A.payload`. The key contract is deployed
  too, and `Linked` speaks of `A.payload`.

**Lemmas of X3** [sketch]: `tokens_lines : tokenise (printL ind cs) = tokensOf (toAstL cs)`
after constant substitution, by induction on `Cst` (trivia and `post` give no token);
`toAstL_toCstL` (exists) to reach the annotated code; `tokens_frame` for the shell text;
`readKey_print`.

## 11. What `formal/baseline` shows

Read for this section: the first pages of its `docs/VACUITY.md`, `SORRY.md` and
`docs/plans/P-03e-memory-layout.md`, and SPEC §15, ADR 0001 and 0006 of this tree. Its claims
are not evidence; they are used as warnings only. Nothing was imported.

- **Worked:** the Yul semantics and weakest-precondition layer; the port of the Rust verifier
  with a conformance runner; the calldata codec; a register of proof holes keyed by
  declaration name with a hash of each statement's type (`SORRY.md`). What was taken: SPEC §15.
- **Did not work, and why.** (1) *Vacuous headlines*: `VACUITY.md` records headline theorems
  whose hypothesis bundle was refuted on the real instance (`ValidV3` at the Poseidon render;
  `LoweringCorrect` refuted outright). A count of open holes did not show it. (2) *Per-output
  proofs and one direct proof against the Reference* (ADR 0001): the lowering did not close.
  (3) *Workarounds for unported parts*: the layout constructor was replaced by a shim that a
  later task had to undo (`P-03e`). (4) The same note warns that regions are phase-scoped and
  overlap, so a global disjointness predicate is false for the real layout.
- **What this design does differently.** Hypotheses are outputs of checking passes
  (`GenFacts`), so they hold of every output; `Supported` has an executable mirror tested on
  real inputs (§6, §8.4). The headline statements are derived from the intermediate ones
  before any is proved (§2, §3), and free parameters are looked for (§12). The planner is
  ported whole before proofs lean on it. Memory is named slots with a live set (P5's pitfall).
- **Worth reusing, with an audit:** the statement-hash register, as a gate of §14. Audit
  needed: what exactly the hash ignores.

## 12. Falsity and vacuity checks made in this pass

### 12.1 F1: the compressed point codec (proved in Lean, law added; decision 75)

`G1CodecLaws` has the decoder-first law for the 48-byte form (`compressedRoundtrip`) and the
encoder-first law only for the 128-byte form (`ofEip_toEip`). No field says
`ofCompressed? (toCompressed Q) = some Q` (`Spec/Assumptions/Codec.lean:98-113`).

Take a codec in which some point `Q'` is not in the image of `ofCompressed?`. A calldata that
carries `toEip Q'` decodes in the contract to `Q'`, and nothing stops the contract accepting
it. The Reference accepts a calldata only if some native proof `π` is read as messages whose
contract encoding is that calldata; `toEip` is injective, so the messages contain `Q'`, which
no `π` decodes to. So the contract accepts and the Reference does not: `Statements.Algebra`
fails in the soundness direction. The same gap is why `SchedWire` cannot be proved from the
present laws: reading `msgsWire E ms` back may give other points with the same compressed
bytes.

For the real BLS12-381 codec the law holds. **Proposal for the user:** add to `G1CodecLaws`
the field `ofCompressed_toCompressed : ∀ Q, c.ofCompressed? (c.toCompressed Q) = some Q`. It
strengthens an existing named assumption. A first step for an agent: try to refute this
argument by building such a codec in Lean with all present laws.

### 12.2 Other free parameters of the headline statements (read in `Statements.lean`)

- `E.delta`, `E.field`: fixed by `RustConstants E` (decision 68).
- `E.dummyQueries`: fixed to `false`. `E.g1`: `G1CodecLaws`, `Decodes`, `Eip2537.Holds`; F1.
- `c₂`, `params`, `vk`: tied to `I` by `Decodes` and to the precompiles by `Eip2537.Holds`.
- `H`: free on purpose; `Shell.callState` makes it the contract's hash and the Reference
  takes the same `H`.
- `product`: tied by `HonestPrecompiles` and `Eip2537.Holds`.
- `fmp`: bounded for `raised`, free for `pin`. To check in L1: `pin` with a large `fmp` (the
  shell's `returnFalse` writes at `fmp`; `Meaning.run` starts from `Shell.entryStore … fmp`).
- `W`: constrained only by `Linked`. To check in L1 and W1 (the key stage) that nothing else of it is read.
- `ni` is not bounded against the calldata size in `Supported`; `Call.size_lt` bounds the
  calldata. To check in C1.
- The `x3` panic of `fEval` is not a fourth event: the contract's `scalar_inv` reverts in the
  same cases, so stage 6 is `none` and the Reference fails (§3.4; `fEval_ref` tested on it).
- `x = 0`: handled by `PointSetsFixed` (§3.1).

Not found false: `Lowering`, `Coverage`, `FailureMonotone`, `GuardFailsClosed`, `MemorySafe`.
None was tested on a concrete input.

### 12.3 Can the hypotheses hold together? (judgement)

- `GenFacts.decoder` quantifies over all worlds, with no `Linked`. The shape checks
  (`VkLoading.yul:102-113`) come after the key load (`:89`), but the code is straight-line, so
  any accepting run has passed them, whatever the key's bytes were. The field can hold; if L2
  finds a branch around them, add `Linked` to the field, not to the shell theorem.
- `HeadChecked.checked` uses `entryD 0 0`. If an empty window does not mean "nothing
  meaningful" there, L1 finds it at its first step.
- `Refines` asks each stage to decide rejection exactly. With `Oracle.ordinary P` and
  `HonestPrecompiles` the run is deterministic, so this can hold at section granularity
  (§3.4, the `success` flag). It is false for a sub-block that ends with `success = 0`, and
  for a block that can `leave` or return a word other than 1; each W-task shows its builder
  has no such exit.
- `AlgebraParts` lets `Tacc` depend on the call; the intended one depends on the plan only.
  Harmless.

## 13. Proposed corrections to SPEC.md and PLAN.md

Line numbers are of the files as read in this pass.

| Where | Text | Proposed |
| --- | --- | --- |
| SPEC §9, lines 1457-1458 | the `gen` sketch uses `plan.toProg`, `prog.wf`, `.layoutUnsafe` | the pipeline of §2: `Plan.build`, builders, `checkL`, lint, print |
| SPEC §9, lines 1553, 1561 | `GenFacts` with `Plan.entryState I` | the record of §2 and `PlanFacts` of §5.3 |
| SPEC §10, lines 1638-1648 | `Typed.run … : Option Unit`, `Decodes E.g1 I vk params`, `Features.solidity`, `VerifierEnv p`, no `fmp`, no `RustConstants` | the statements of §3 |
| SPEC §2.4, §2.5 | `algebra` without `Linked`, `G1CodecLaws`, `RustConstants`; `Excluded` without `ni`; the two directions without `fmp` | align with `Statements.lean` |
| SPEC §2.3, line 178 | "`Features.solidity` hard-codes one setting" | the statements use `Features.of I.render` |
| SPEC §11 | the list of conjuncts | the table of §6 |
| SPEC §9, "Text to tree" | the round trip as a test | the statement of §10 (approved; corrected) |
| PLAN §4 | sub-agents on "Opus 5.5" | Opus 5.6 (not re-read in this pass; from the brief) |
| PLAN §5.2, line 819 | `Typed.lean … (optional)` | not optional (§3.2) |
| PLAN §5.2 | `Proofs/Lowering/Qvm.lean` as hand-proved blocks | removed by decision 51 (from my earlier reading; line not re-checked) |
| PLAN §5.9, line 1043 | the row `Proofs/Engine`, `Mem` | no such directories (`Proofs/` has Algebra, Coverage, Lowering, Text, Yul) |
| PLAN §5.9 | budgets for the generator | the estimates of §5.2 |
| PLAN §7 | order | the graph of §9.1 |
| `Spec/Exclusions.lean` header | the schedule hypotheses "not yet proved" | done: proved in `Proofs/Algebra/Schedule/` |

## 14. Automatic gates

| Gate | Where | Fails when |
| --- | --- | --- |
| No `sorry` in the main library | after `lake build Midfall`: a walk of the environment for `sorryAx` in any declaration of a `Midfall.*` module, not a text search | any is found. `Skeleton/` is outside the library and never imported by it |
| Axioms of the eight statements and `PrintedText` | `#print axioms` in a test file, compared with a stored list | anything beyond `propext`, `Classical.choice`, `Quot.sound` |
| No `axiom`, `native_decide`, `unsafe`, `opaque`, `implemented_by` | text search over `Midfall/`, with the axiom gate behind it | a match |
| Statement-file hash | hash of the elaborated types of the declarations of `Statements.lean`, `Spec/Supported.lean`, `Spec/Input.lean`, `Spec/Assumptions/*`, stored with the decision that approved it | the hash changes without a new approved decision |
| Byte comparisons | `midfall-corpus` on every v1 corpus directory: program, constants, key contract, verifier | a byte differs (`pin`) |
| Membership | `midfall-corpus`: `Supported.check`, `Plan.build` (§8.4) | either fails on a v1 corpus input |
| Refusals | one synthetic input per `PlanError` constructor | the expected constructor is not returned |
| Deployed text | `midfall-nightfall`, `midfall-qvm-deployed`, `midfall-text-test` | as today |
| Conformance | `midfall-conformance` on both bundles | a value differs |
| Documentation | the headings of SPEC §13.4 in each module | a module lacks them |

## 15. Open

- For the user's information: the cost table of §8.3. F1 and the choice in §10 are settled
  (decision 75).
- P0; whether the started compiler port takes addresses or symbolic operands.
- Part 1 of `f_eval` has no exact statement: its builder is not in the library.
- **`Garbage` (W0): which checked precompile call takes each proof point is not verified per
  message kind.** A point that none takes would make `Statements.Algebra` false.
- Whether the transcript reader accepts the identity point as a commitment (stage 3).
- Hypothesis 5 of §3.1 (one `linear` commitment) and the `l_last` rotation in hypothesis 3.
- Stage bodies and the part-1 and part-2 statements other than those of §3.5 are sketches.
  `refines_v` was not tested on a concrete store.
- `wellFormedKey` has no definition. `twoNegative` is unchecked against the `shape-*` circuits.
- Not re-read in this pass: `GLOSSARY.md`, `reference-port-inventory.md`, SPEC §12.1, the
  compiler port's files, `layout/memory.rs:581-939`, `protocol/mod.rs:685-910`.
