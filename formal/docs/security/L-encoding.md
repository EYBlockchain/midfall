# L. Encodings: T11 (one accepted encoding per proof), T12 (the inputs are bound by the chain)

Status: wave 2, 2026-12-27 (agent T1112). Files:
`formal/security/MidfallSecurity/Code/{Canonical,InputsBound}.lean`. Both build with
`lake build MidfallSecurity.Code.InputsBound` (it imports `Code.Canonical`); neither is in the
package root `MidfallSecurity.lean` yet (read-only for this agent). No `sorry` in either file:
every declaration below is **[proved]**, and `#print axioms` lists only `propext`,
`Classical.choice`, `Quot.sound`. Source: SECURITY-SPEC §3.3, §7.8, §10.3, §10.7;
DELEGATION W6.4, W6.5.

## 1. T11: `Statements.CanonicalProof`, proved

```lean
theorem canonicalProof (L : Layers p G₁ G₂ Gₜ) (hL : L.schedule = pointSchedule) :
    Statements.CanonicalProof L
```

**Instantiation.** `CanonicalProof` reads one field of `Layers`, `schedule`. It is proved for
the main package's read schedule, `Midfall.Reference.schedule vk F` (`Gen/Plan/Schedule.lean`:
commitments, evaluations, opening), written as point flags: `pointSchedule vk F _ :=
(schedule vk F).map slotIsPoint`. Layer A has no schedule of its own; its `verify_iff_scheduled`
(M0) uses the same `schedule`. The matching `slot` field is `msgIsPoint`, and
`map_msgIsPoint_iff` says T1's condition `ms.map L.slot = L.schedule vk F inst` is then exactly
layer A's `ms.map Msg.slot = schedule vk F`. `Layers.ofLayers` should use these two.

**Proof.** The length: `verify_iff_scheduled` writes an accepted `π` as `msgsWire E ms` with `ms`
of the key's slots; `msgsWire_size` and `widths_eq_pointSchedule` give `48·#points + 32·#scalars`
(`accepted_size`). The equality: by `verify_iff_msgs` the verifier reads some `ms` from an
accepted `π`, and `msgsWire_eq_of_readMsgs` says `msgsWire E ms = π`; two accepted proofs with
the same read messages are both `msgsWire E ms` (`accepted_eq_of_readMsgs`).

**What carries it.** Not the injectivity of `msgsWire`, which the sketch in `Statements.lean`
names, but the decoder-first codec law `compressedRoundtrip` (a point read from 48 bytes
re-encodes to the same bytes) and the canonicity test inside `frOfRepr?`. Injectivity
(`msgsWire_inj`, from the encoder-first laws and `p ≤ 2^256`) is the converse: among lists of the
key's slots the bytes fix the messages. It gives `scheduled_msgs_unique`: the `ms` of T1 is
determined by `π`, which the assembly of T1 can use.

**Does not say:** that a proof of the right length is accepted; anything about two different
message lists (simulation extractability, out of scope).

## 2. T12: the frozen statement is vacuous

*Found by:* trying to prove `Statements.InputsBound runDigests` from `blocks_injective` and
seeing that the statement's last disjunct never uses the runs.

`Statements.InputsBound digests` ends with `∨ ∃ a b : Bytes, a ≠ b ∧ H a = H b`. A transcript
hash is `Bytes → BitVec 256`, from an infinite type to a finite one, so it always has a collision
(`exists_collision`, pigeonhole). The statement therefore holds for every `digests`, a constant
one included (`inputsBound_any`), and `inputsBound : Statements.InputsBound runDigests` is proved
that way. The proof says nothing about the chain. The brief expected that a constant `digests`
makes the statement false; with the collision ranging over all of `Bytes`, it does not.

### 2.1 What the chain does bind (proved)

The collision has to be among the hash inputs the two runs make, `queriesOf` (layer A, the inputs
layer G counts). With that collision, three facts hold, each proved:

```lean
theorem inputsBound_queries (E) (H) (F) (vk) (hE : EnvOk E F) (inst inst') (ms ms')
    (hms : ms.map Msg.slot = schedule vk F) (hms' : ms'.map Msg.slot = schedule vk F)
    (h : runDigests H E F vk inst ms = runDigests H E F vk inst' ms') :
    (inst = inst' ∧ ms.dropLast = ms'.dropLast) ∨
      ∃ a ∈ queriesOf H E vk F inst ms, ∃ b ∈ queriesOf H E vk F inst' ms', a ≠ b ∧ H a = H b

theorem inputsBound_inst (E) (H) (F) (vk) (hE : EnvOk E F) (inst inst') (ms ms')
    (hn : inst.size < p) (hn' : inst'.size < p)
    (h : runDigests H E F vk inst ms = runDigests H E F vk inst' ms') :
    inst = inst' ∨ ∃ a ∈ queriesOf H E vk F inst ms, ∃ b ∈ queriesOf H E vk F inst' ms', a ≠ b ∧ H a = H b

theorem queriesOf_eq_of_dropLast (E) (H) (F) (vk) (inst) (ms ms') (hms) (hms')
    (hd : ms.dropLast = ms'.dropLast) :
    queriesOf H E vk F inst ms = queriesOf H E vk F inst ms' ∧
      runDigests H E F vk inst ms = runDigests H E F vk inst ms'
```

1. **The inputs and all messages but the last** are bound, for message lists of the key's
   schedule, with no hypothesis on the sizes (`inputsBound_queries`).
2. **The inputs alone** are bound for any message lists, of any pattern or length, when both
   arrays have fewer than `p` entries (`inputsBound_inst`).
3. **The last message is not bound** (`queriesOf_eq_of_dropLast`). The final round reads the
   opening proof `pi` and squeezes nothing (`rounds` ends with `(1, 0)`): `pi` enters no hash
   input. Two scheduled lists that differ only in `pi` have the same hash inputs and digests for
   every hash, so for a hash with no collision among one run's own inputs, "`ms = ms'` or a
   collision among the chain's inputs" is false. `pi` is bound by the pairing check, not by the
   chain. The conclusion `ms.dropLast` is sharp. *Found by:* the proof of `inputsBound_queries`
   stops at the last squeeze; confirmed on the toy gate key (§4, experiment F).
4. **Without the schedule, messages are not bound.** In a round of two messages, the identity
   point and the zero scalar in either order are 160 zero bytes both ways (`toEip_one`, and
   `frToInputBE 0`), so the blocks, the hash inputs and the digests agree while the lists differ.
   *Found by:* the shape hypothesis of `chainQueries_inj`; confirmed on the toy key (experiment E).

### 2.2 The instantiation

`runDigests H E F vk inst ms := chainDigests H ByteArray.empty (blocks E vk F inst ms)`: layer
A's digests of the run's blocks, the list `Abs.challenges` reduces modulo `p`. That it is the
Reference's own digest sequence is layer A's `challenge_eq` (M1, still `sorry`); none of the
theorems above depends on it. In the frozen statement the instantiation is irrelevant (§2). In
the proposed one it is the content: the proof uses `chainDigests_eq_map` (the digests are `H`
mapped over `queriesOf`), so `digests` and `queries` must be the chain's, together. A constant
`digests` would make the proposed statement false for any hash without collisions on the two
runs' inputs; `queries := []` would turn the collision disjunct off and make it false for the
same reason.

### 2.3 Proposed restatement (for the main session, statement-changes)

Replace `Statements.InputsBound` by a version that names the queries and the schedule and drops
the size hypothesis (both proved above; `runDigests` and `queriesOf` instantiate them):

```lean
def Statements.InputsBound (digests : Hash → … → List H256) (queries : Hash → … → List Bytes) : Prop :=
  ∀ E H F vk, EnvOk E F → KeyShape vk F →
    ∀ inst inst' ms ms', ms.map Msg.slot = schedule vk F → ms'.map Msg.slot = schedule vk F →
      digests H E F vk inst ms = digests H E F vk inst' ms' →
        (inst = inst' ∧ ms.dropLast = ms'.dropLast) ∨
          ∃ a ∈ queries H E F vk inst ms, ∃ b ∈ queries H E F vk inst' ms', a ≠ b ∧ H a = H b
```

with the inputs-only form `inputsBound_inst` as a second conjunct if the owner wants "the
challenge cannot be reused for other public inputs" without the schedule. `Statements.Code` would
take `queries` too. `KeyShape` is not used by the proofs (kept for uniformity with T11).

## 3. The unequal-size question (SPEC §10.3, §10.7): answered

*Found by:* reading layer A's `head` against `parseTrace` (`Exec/Verifier.lean:182-186`) and
Rust `proofs/src/plonk/verifier.rs:96-102`; then the experiments of §4.

**The premise is wrong: the chain absorbs the length.** Rust absorbs, per instance column,
`F::from_u128(instance.len() as u128)` before the values (`verifier.rs:98`); the port and layer
A's `head` do the same (`frToInputBE (inst.size : Fr p)`). SPEC §10.3 ("no label, no domain
separator") is right about labels; the docstring of `Statements.InputsBound` ("the chain is
unlabelled and absorbs no length") is not, and SPEC §7.8's open question is closed below. The
length word sits at bytes 160 to 191 of every run's
first hash input, after the key digest (32 bytes) and the identity commitment (128 bytes).

Results:

1. `firstQuery_size_mod`: equal first hash inputs give `n ≡ n' (mod p)`, whatever the messages.
2. With fewer than `p` inputs on both sides, unequal sizes never align (`inputsBound_inst`). In
   Rust a length is a `usize`, below `2^64`, and BLS12-381's `p` is above `2^254`: the cast never
   wraps, so for every input Rust can be given this case is the only one.
3. With message lists of the key's schedule, unequal sizes never align, whatever the sizes
   (`inputsBound_queries` has no size hypothesis): the first hash input has `192 + 32·n +` a
   length the slots fix, so equal inputs force equal `n`.
4. Otherwise they can align, and the toy field shows it (experiment D, §4): sizes `n' = n + kp`
   with the same length word, and a first round that absorbs `32·k·p` fewer message bytes in the
   longer run. Scheduled lists absorb a fixed number of bytes per round, so that needs
   unscheduled message lists, and at least `p/4` messages before the first squeeze (a missing
   point saves 128 bytes); at least `p` when both lists have every round's messages, since then
   `n' − n = 3·(a − a')` with `a` the number of points, and `p ∤ 3`. Bytes found, on `ZMod 7681`, a key with 7681 advice
   columns in its one phase:
   run 1, no public input, 7681 identity points; run 2, 23043 (`= 3·7681`) zero public inputs,
   7681 zero scalars; the same seven later messages. Both first hash inputs are the same 983 360
   bytes (`frToInputBE 4242`, then 128 zero bytes, then the length word `0` (`23043 mod 7681 = 0`),
   then 983 168 zero bytes); the ten digests agree. For BLS12-381 a key would need about `2^252`
   messages before its first squeeze.

**Consequence for T12:** the hypothesis `inst.size = inst'.size` can be dropped, given either the
schedule hypotheses or `inst.size < p` (§2.3 drops it).

## 4. Experiments (toy gate key, `ZMod 7681`, `Witness/Gate.lean`)

Run with `lake env lean <file>` from `formal/security` (about 30 s each; the file imports the
prebuilt `MidfallSecurity.Witness.Gate` and `MidfallSecurity.Abstract.Chain` and defines nothing
in the package). The toy codec writes a point as its logarithm, big-endian, in 128 bytes.

| | Experiment | Result |
|---|---|---|
| A | `inst = #[4,9,25]` against `inst ++ 7681 zeros`, honest messages | length words equal (bytes 160-191); first hash inputs 416 and 246 208 bytes; first difference at byte 414 |
| B | sizes `n ≠ n'` in `[0, 12]`, zero inputs, first-round message none / identity / zero scalar / point 5 / scalar 7 on each side | 0 equal first hash inputs among 3 900 pairs |
| C | `n ∈ [0, 3]` against `n + 7681`, same message kinds | length words equal in all 100 pairs; 0 equal first hash inputs (lengths differ) |
| D | key with 7681 phase-0 advice columns; §3 item 4 | first hash inputs equal (983 360 bytes); all 10 digests equal |
| E | honest proof, round of `x`: `[g1 1, fr 0]` against `[fr 0, g1 1]` | digests equal, slot patterns differ |
| F | honest proof with its last point (`pi`, logarithm 3425) replaced by logarithm 77 | hash inputs and digests equal |

The toy round list is `[(1,0), (0,1), (0,2), (0,1), (0,1), (2,1), (2,2), (1,1), (1,1), (1,0)]`:
eight messages, ten hash inputs. The core of experiment D:

```lean
def vkBig : VerifyingKey F G :=
  { vk with cs := { vk.cs with numAdviceColumns := 7681, adviceColumnPhase := Array.replicate 7681 ⟨0⟩ } }
def digs (k) (inst) (ms) := (chainDigests toyHash ByteArray.empty (blocks env k Features.solidity inst ms)).map BitVec.toNat
#eval digs vkBig #[] (List.replicate 7681 (.g1 1) ++ msgs.drop 1)
   == digs vkBig (Array.replicate 23043 0) (List.replicate 7681 (.fr 0) ++ msgs.drop 1)   -- true
```

## 5. Hypotheses and why

| Hypothesis | Where | Why |
|---|---|---|
| `EnvOk.codec` (`compressedRoundtrip`) | `accepted_eq_of_readMsgs` | two encodings of one point would be read as one message |
| `EnvOk.codec` (`ofCompressed_toCompressed`, widths), `EnvOk.small` | `msgsWire_inj`, `scheduled_msgs_unique` | encoder-first inversion; a scalar not cut to 32 bytes |
| `KeyShape.pointSets` | `accepted_size` | the number of opening scalars must not depend on `x` |
| `EnvOk.codec` (`toEip` width, `ofEip_toEip`), `EnvOk.small` | `inputsBound_queries`, `inputsBound_inst` | the blocks are injective encodings (layer A's `encodeContractProof_inj`) |
| `hms`, `hms'` (scheduled lists) | `inputsBound_queries` | §2.1 item 4 |
| `inst.size < p` on both sides | `inputsBound_inst` | §3 item 4 |

## 6. Work breakdown

| Lemma or group | Lean lines | Difficulty | Depends on | Status |
|---|---|---|---|---|
| `slotIsPoint`, `msgIsPoint`, `pointSchedule`, `map_msgIsPoint_iff`, `widths_eq_pointSchedule` | 50 | easy | `schedule`, `widths` | **done** |
| `msgWire_inj`, `msgsWire_inj`, `bytes_append_inj(_right)` | 70 | easy | codec laws, `frOfRepr_frToRepr` | **done** |
| `accepted_size`, `accepted_eq_of_readMsgs`, `scheduled_msgs_unique` | 50 | easy | `verify_iff_scheduled`, `verify_iff_msgs`, `msgsWire_eq_of_readMsgs` | **done** |
| T11 `canonicalProof` | 5 | easy | the above | **done** (for `L.schedule = pointSchedule`) |
| `exists_collision`, `inputsBound_any`, T12 `inputsBound` | 30 | easy | pigeonhole | **done**; the statement is vacuous (§2) |
| `squeezes_fst`, `chainDigests_eq_map`, `eq_of_map_eq_of_noCollision` | 35 | easy | none | **done** |
| `chainQueries_inj`, `chainQueries_snoc_unsqueezed`, `chainQueries_head` | 90 | medium | `bytes_append_inj_right` | **done** |
| `blocks_go_append`, `_take`, `_snd`, `_shape`, `boundRounds`, `rounds_eq`, `boundRounds_snd`, `_sum`, `queriesOf_eq(_head)` | 100 | easy | layer A's `blocks_go_cons`, `rounds_sum` | **done** |
| `encode_fr_size`, `encode_fr_inj`, `head_inj`, `firstQuery_size_mod` | 60 | easy | `encodeContractProof_inj`, `natToBytesBE_32_inj` | **done** |
| `inputsBound_queries`, `inputsBound_inst`, `queriesOf_eq_of_dropLast` | 130 | medium | the above, `blocks_go_inj` | **done** |
| Unequal-size search (W6.5) | n/a | n/a | toy gate key | **done**: §3, §4 |
| Restating T12 (§2.3) | n/a | n/a | owner | open: main session decides |
| `runDigests` is the Reference's digest sequence | n/a | medium | layer A `challenge_eq` (M1) | open (layer A) |
| Add `Code.Canonical`, `Code.InputsBound` to `MidfallSecurity.lean` | 2 | easy | main session | open |
