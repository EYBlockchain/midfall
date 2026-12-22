import Midfall.Reference.Common.Curve
import Midfall.Reference.Common.Bytes
import Midfall.Reference.Common.Codec
import Midfall.Reference.Common.Keccak
import Midfall.Reference.Exec.Features
import Midfall.Reference.Exec.Error
import Midfall.Reference.Exec.Types
import Midfall.Reference.Exec.VerifyingKey
import Midfall.Reference.Exec.Kzg.Msm
import Midfall.Reference.Exec.Transcript
import Midfall.Reference.Exec.Arith
import Midfall.Reference.Exec.Pcs
import Midfall.Reference.Exec.Verifier

/-!
# Midfall.Reference.Exec.Native: the Rust verifier's entry point, and its message-level twin

## Purpose
The top of the port of the Rust verifier, in the Reference layer (the Rust verifier as Lean
functions; docs/SPEC.md §2.3, §3). `verifyNative` is the composition the Rust test of the
Solidity verifier runs on a native proof: start a Keccak transcript on the proof bytes, run
`prepare`, require the transcript to be empty, run the final pairing check.
`Midfall/Reference/Verdict.lean` defines `Reference.verify` from it (equal at Keccak by `rfl`),
and `Exec/TranscriptLog.lean`, `Midfall/Reference/AccumulatorVerdict.lean`,
`Midfall/Reference/Calldata/Codec.lean` and `Midfall/Spec/Input.lean` use its definitions.

## Main definitions
* `VerifierEnv`: the values the port takes as parameters where Rust fixes them: the G1 codec,
  the field constants, `delta`, and whether the multi-open adds dummy queries.
* `Hash`: a transcript hash, bytes to a 256-bit word.
* `msgWire`: the wire bytes of one message (48-byte compressed point, 32-byte scalar).
* `prepareWith`, `prepare`: Rust's `prepare` (`proofs/src/plonk/verifier.rs:659-696`) with the
  environment bundled; `prepare` is `prepareWith`.
* `verifyNativeWith`, `verifyNative`: the composition of
  `proofs/solidity-verifier/src/test.rs:362-374`, for one proof whose committed instance is the
  identity and whose one public-input column is `inst`, with Keccak.
* `decodeRust`: the messages a run of `prepare` on the proof bytes read, taken from the
  transcript's read log; `none` when the run fails or leaves bytes unread.
* `prepareMsgs`, `verifyMsgs`: the same verifier driven by a message list: the messages are
  re-encoded to wire bytes and the same `prepare` runs, with the caller's hash.

## Main statements
None (definitions only). The equivalence of `verifyNative` and `verifyMsgs` is in
`Exec/NativeIffMsgs.lean`.

## Proof strategy
Not applicable. Two choices are made so that the proofs elsewhere stay short. `decodeRust`
reads the transcript log of the run instead of re-deriving the read schedule, so there is one
schedule, not two that must be proved to agree; the schedule depends on the number of proofs and
of committed instance columns, which is why `decodeRust` takes `inst` and uses the shape
`verifyNative` hard-codes. `prepareMsgs` goes through the byte level rather than a separate
message interpreter, so that both sides of `verifyNative_iff_msgs_codec` run the same code.

## Assumptions
The fields of `VerifierEnv` are free parameters; the verdict is Rust's only at Rust's values
(docs/port-audit.md F3 for `delta` and the field constants, F5 for the codec, F1 and
docs/PLAN.md §3 decision 22 for `dummyQueries`, which the statements fix to `false`). Only the
Keccak transcript is modelled; the Blake2b transcript is out of scope.

## References
docs/SPEC.md §2.3; `proofs/src/plonk/verifier.rs:659-696`;
`proofs/solidity-verifier/src/test.rs:362-374`; docs/port-audit.md, review table
"Exec/Native.lean, NativeIffMsgs.lean, TranscriptLog*.lean", F1, F3, F5.
-/

namespace Midfall.Halo2

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- The values the verifier needs that the port takes as parameters, where Rust fixes them by
    the curve, the field or the build (docs/port-audit.md F1, F3, F5). -/
structure VerifierEnv (p : ℕ) [Fact (Nat.Prime p)] (G₁ G₂ Gₜ : Type)
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ] where
  /-- The G1 codec: compressed decoding and encoding, and the 128-byte EIP-2537 form the
      transcript absorbs. Rust's is blst's (docs/port-audit.md F5). -/
  g1 : G1Codec G₁
  /-- The scalar field's constants, Rust's `ff::PrimeField` constants (docs/port-audit.md F3). -/
  field : FieldConsts (Fr p)
  /-- `F::DELTA`, read by the permutation argument (`proofs/src/plonk/permutation.rs:262`;
      docs/port-audit.md F3). -/
  delta : Fr p
  /-- Whether the KZG multi-open adds dummy queries (audit F1; PLAN §3 decision 22). It is the
      one Boolean that decides it, and it stands for the whole Rust condition at the pin:
      `midnight-proofs` compiled with its feature `fewer-point-sets` (`proofs/Cargo.toml:112`)
      and the thread-local run-time switch on (`fewer_point_sets_enabled()`,
      `proofs/src/poly/kzg/mod.rs:31-64`, `:80-89`; read at `:333-334`). The switch is `true`
      by default (`:36`) and is changed only by `scoped_fewer_point_sets` (`:96-106`).

      The cargo feature is turned on by any of `solidity-verifier`'s `outer-fewer-point-sets`
      (`proofs/solidity-verifier/Cargo.toml:82`) or `in-circuit-fewer-point-sets` (`:80`, through
      `aggregation/Cargo.toml:55-56`), `aggregation`'s `proof-fewer-point-sets` (`:54`), or
      `circuits`' `fewer-point-sets` (`circuits/Cargo.toml:64-66`), because cargo unifies the
      features of the one `midnight-proofs`. It is not `Features.outerFewerPointSets`, which is
      the generator's own feature and does not gate the verifier.

      `true`: `multiPrepare` reads one scalar per dummy query before `x1` (`mod.rs:334-357`).
      `false`: the queries are used as given. The statements fix it to `false` (SPEC §2.3). -/
  dummyQueries : Bool

/-- A transcript hash: bytes to a 256-bit word. Keccak for execution; the theorems about the
    transcript hold for every value. -/
abbrev Hash := Bytes → H256


/-- The wire encoding of one message: a G1 point is its 48-byte compressed form,
    a scalar its little-endian repr - the same two widths Transcript.read logged. -/
def msgWire {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
    (E : VerifierEnv p G₁ G₂ Gₜ) : Msg (Fr p) G₁ → Bytes
  | Msg.g1 P => E.g1.toCompressed P
  | Msg.fr s => frToRepr (p := p) s

/-- rust: proofs/src/plonk/verifier.rs:659-696 (Verifier::prepare), at the arity
    the port actually needs. `Midfall.Halo2.Verifier.prepare` is the faithful def;
    this takes the environment bundled in `VerifierEnv` and one list per proof.
    `committed` is the per-instance-column list of
    committed G1 points and `inst` the per-column instance values. -/
def prepareWith (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁)
    (committed : List (List G₁)) (inst : List (List (List (Fr p)))) :
    TranscriptM (DualMSM (Fr p) G₁ G₂ Gₜ) :=
  Verifier.prepare (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.delta F
    (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk
    (committed.map (fun r => r.toArray)).toArray
    (inst.map (fun row => (row.map (fun col => col.toArray)).toArray)).toArray

/-- rust: proofs/solidity-verifier/src/test.rs:362-374, the canonical composition
    (`init_from_bytes` :362-363, `prepare` :364-370, `assert_empty` :371, `verify`
    :372-374), at the arity the port actually needs. Compare `verifyNative` below: identical
    body, three more parameters. The committed instance is the identity and there
    is exactly one proof, which is what test.rs:366-367 passes. -/
def verifyNativeWith {Gₜ : Type} [Group Gₜ] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (proof : Bytes) :
    Except Fault Unit := do
  -- Gₜ is a phantom of DualMSM, so it has to be named: nothing in the
  -- arguments pins it.
  let m := prepareWith (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]
  let (g, t) ← StateT.run m (Transcript.initFromBytes proof)
  t.assertEmpty
  unless DualMSM.check g params do throw (Fault.error Error.opening)

/-- rust: proofs/src/plonk/verifier.rs Verifier::prepare. Absorbs the proof
    stream, squeezes the challenges, evaluates the quotient identity and builds
    the dual MSM. `committed` is the per-instance-column list of committed G1
    points and `inst` the per-column instance values.

    The environment the port needs (`G1Codec`, `FieldConsts`, `delta`, the
    dummy-query switch) arrives bundled in `VerifierEnv` rather than as separate
    arguments. The body is `prepareWith`. -/
def prepare (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁)
    (committed : List (List G₁)) (inst : List (List (List (Fr p)))) :
    TranscriptM (DualMSM (Fr p) G₁ G₂ Gₜ) :=
  prepareWith (Gₜ := Gₜ) E F vk committed inst

/-- rust: proofs/solidity-verifier/src/test.rs:362-374, the canonical
    composition: `init_from_bytes`, `prepare` with one proof whose committed instance is the
    identity and whose public-input column is `inst`, `assert_empty`, then the pairing check
    (`DualMSM.check`), with Keccak. The same body as `verifyNativeWith`. -/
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

/-- Schedule-driven decode of a proof stream into the messages the verifier
    absorbs.

    The schedule is not a function of `(F, vk, pi)` alone: it depends on the
    number of proofs and committed instance columns, so `inst` is part of the
    arity and the Solidity shape is the one `verifyNative`
    hard-codes. The reads inside `multiPrepare` are captured by the transcript
    log rather than re-derived. -/
def decodeRust (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes) :
    Option (List (Msg (Fr p) G₁)) := do
  -- The messages are whatever the pipeline actually consumed, recorded by
  -- Transcript.read. Deriving them this way is deliberate: a hand-written second
  -- copy of the schedule could drift from the verifier's. If the run faults, there
  -- is no message stream; if it leaves trailing bytes, the proof is not exactly the
  -- schedule either.
  let t0 := Transcript.initFromBytes π
  let (_, t) ← (prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run t0 |>.toOption
  if t.buffer.size ≠ t.pos then none
  else
    let wG1 := (hashableG1 E.g1).width
    let wFr := (hashableFr (p := p)).width
    t.log.toList.mapM fun rec =>
      if rec.1 == wG1 then (E.g1.ofCompressed? rec.2).map Msg.g1
      else if rec.1 == wFr then (frOfRepr? (p := p) rec.2).map Msg.fr
      else none

/-- `prepare` driven by already-decoded messages instead of a byte stream.

    `H` is honoured through `Transcript.initWithHash`, so the result depends on
    `H`: this is not keccak-only with an ignored argument. Going through the byte level
    rather than a parallel message-driven interpreter is what keeps
    `verifyNative_iff_msgs_codec` near a definitional unfolding: both sides execute one
    schedule. -/
def prepareMsgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    Except Fault (DualMSM (Fr p) G₁ G₂ Gₜ) := do
  -- Re-serialise the messages to the wire bytes the transcript would have read,
  -- then run the same pipeline with the caller's hash. Going through the byte
  -- level rather than a parallel message-driven interpreter is what keeps
  -- verifyNative_iff_msgs_codec close to a definitional unfolding: both sides execute
  -- one schedule, not two that must be proved to agree.
  let bytes := ms.foldl (init := Bytes.empty)
    (fun acc m => ByteArray.append acc (msgWire E m))
  let (g, t) ← (prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
    (Transcript.initWithHash H bytes)
  t.assertEmpty
  pure g

/-- `verifyNative` at the message level: the same pipeline, with the messages
    re-serialised to the wire bytes and the caller's hash honoured. -/
def verifyMsgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    Except Fault Unit := do
  let g ← prepareMsgs (Gₜ := Gₜ) E H F vk inst ms
  unless DualMSM.check g params do throw (Fault.error Error.opening)

end Midfall.Halo2
