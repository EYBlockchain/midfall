import Midfall.Reference.Exec.Native
import Midfall.Reference.Exec.NativeIffMsgs
import Midfall.Reference.Exec.Accumulator
import Midfall.Reference.Calldata.Codec

/-!
# Midfall.Reference.Verdict: what "the Rust verifier accepts this call" means

## Purpose
The right-hand side of the headline theorem (docs/SPEC.md §2.3), for the proof part of a call.
Layer: Reference. Nothing here mentions Yul, memory, the generator or a calldata layout.
Imported by `Midfall/Reference/Accepts.lean`, which adds the count of public inputs and the
accumulator check.

The contract and the Rust verifier do not read the same bytes. The Rust verifier reads a *native*
proof, in which a curve point is 48 compressed bytes. The contract reads calldata in which the
same point is 128 uncompressed bytes (EIP-2537 form), after a 4-byte selector and ABI head words,
and followed by the public inputs. Host-side Rust converts one into the other: `repack_proof`
(`proofs/solidity-verifier/src/lowering/calldata.rs:42-113`) then `evm::encode_calldata`
(`evm.rs:22-39`), either through `encode_calldata` (`calldata.rs:116-133`, which also checks the
instance count) or called directly. The verdict below says: the calldata is the contract
encoding (`repack`) of the messages that the Rust verifier reads from some native proof it
accepts. `repack` is not a port of either Rust program: it encodes the verifier's own reads,
where Rust walks the generator's layout plan. The two agree on every accepted proof whose reads
follow that plan (docs/port-audit.md, "Which Rust function `repack` models", finding G2).

## Main definitions
* `Reference.verify`: the Rust verifier on native proof bytes, with the hash as a parameter.
  At Keccak it is the port's `verifyNative`, definitionally (`verify_keccak`).
* `Reference.readMsgs`: the list of points and scalars the Rust verifier reads from a native
  proof, in order. At Keccak it is the port's `decodeRust` (`readMsgs_keccak`).
* `Reference.repack`: the calldata the contract expects for a native proof and public inputs.
* `Reference.AcceptsProof`: some native proof and public inputs are accepted by `verify`, and
  the given calldata is their `repack`.

## Main statements
* `verify_keccak`, `readMsgs_keccak`: the two definitions specialise to the port's, by `rfl`.
* `verify_iff_msgs`: for every hash `H`, `verify` accepts a native proof exactly when
  `readMsgs` reads a message list from it that `verifyMsgs` (with the same `H`) accepts.
* `acceptsProof_iff`: for every hash `H`, `AcceptsProof` is the same as "the calldata encodes
  a message list that the message-level verifier `verifyMsgs` accepts". This is the form meant
  for the algebra proofs.
* `acceptsProof_keccak_iff`: the same at Keccak, phrased with the port's `decodeRust`.
* `verify_eq_verifyShape`, `readMsgs_eq_some_iff`: the two definitions in run-level form.

## Proof strategy
`verify_iff_msgs` recognises `verify` and `readMsgs` as the run of `prepare` from
`Transcript.initWithHash H π` (`verify_eq_verifyShape`, `readMsgs_eq_some_iff`) and applies
`verifyShape_iff_msgs_hash` (`Exec/NativeIffMsgs.lean`). `acceptsProof_iff` unfolds the definitions
and applies `verify_iff_msgs`; the message list on both sides is the one `readMsgs` returns.
`acceptsProof_keccak_iff` is `acceptsProof_iff` at `H = keccak256`, with `readMsgs_keccak`.

## Assumptions
None in the definitions. The theorems need one codec law, that the compressed encoding is
canonical: a point that `ofCompressed?` returns re-compresses to the bytes it was read from
(`G1Codec.compressedRoundtrip`). Nothing is assumed of the hash. The definitions are Rust's
verifier only when the environment's parameters have Rust's values (docs/SPEC.md §2.3, "Which
Rust verifier this is"; audit findings F1 to F6).

## References
docs/SPEC.md §2.3. Rust: `proofs/src/plonk/verifier.rs` (`prepare`),
`proofs/solidity-verifier/src/test.rs:362-373` (the composition `verify` ports),
`proofs/solidity-verifier/src/lowering/calldata.rs:42-133` and `evm.rs:22-39` (the conversion).
docs/port-audit.md: review table "Verdict.lean, Accepts.lean"; second pass, findings G1 to G3.
-/

set_option autoImplicit false

namespace Midfall.Reference

open Midfall Midfall.Halo2 Midfall.Lowering

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The Rust verifier on native proof bytes**, with the transcript hash `H` as a parameter.

    It runs the port of `Verifier::prepare` on the proof `π` (one proof, one public-input column
    holding `inst`, and a committed instance equal to the identity point, which is the shape the
    generated contract supports), requires that no proof byte is left unread, and checks the
    final pairing equation.

    Rust: `proofs/solidity-verifier/src/test.rs:362-373`. Difference from the port's
    `verifyNative`: only that the hash is a parameter; see `verify_keccak`. -/
def verify (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (π : Bytes) : Except Fault Unit := do
  let (g, t) ← (prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
    (Transcript.initWithHash H π)
  t.assertEmpty
  unless DualMSM.check g params do throw (Fault.error Error.opening)

/-- **The messages the Rust verifier reads** from the native proof `π`, in order: each is a
    curve point (48 compressed bytes on the wire) or a scalar (32 bytes).

    `none` if the verifier's reading fails, or if it stops before the end of `π`. The list is
    taken from the log that the port's `Transcript.read` keeps, so it is by construction what
    the verifier consumed and not a second description of the proof format. -/
def readMsgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes) :
    Option (List (Msg (Fr p) G₁)) := do
  let (_, t) ← ((prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
    (Transcript.initWithHash H π)).toOption
  if t.buffer.size ≠ t.pos then none
  else
    let wG1 := (hashableG1 E.g1).width
    let wFr := (hashableFr (p := p)).width
    t.log.toList.mapM fun rec =>
      if rec.1 == wG1 then (E.g1.ofCompressed? rec.2).map Msg.g1
      else if rec.1 == wFr then (frOfRepr? (p := p) rec.2).map Msg.fr
      else none

/-- **The calldata the contract expects** for the native proof `π` and public inputs `inst`:
    the selector and ABI head, then every message of `π` in the contract's byte form (a point as
    128 bytes, a scalar as a 32-byte big-endian word), then the public inputs as words.

    `none` when `π` is not something the verifier can read to its end. -/
def repack (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes) : Option Bytes :=
  (readMsgs (Gₜ := Gₜ) E H F vk inst π).map fun ms =>
    calldataOf E.g1 ms (inst.toList.map frWord)

/-- **The Rust verifier accepts the proof this calldata carries.**

    In words: there are a native proof `π` and public inputs `inst` such that the Rust verifier
    accepts `π` for `inst`, and `cd` is `repack` of `π` and `inst`: the contract encoding of the
    messages the verifier read. That is the calldata Rust's conversion produces for `π` and
    `inst` when the verifier's reads follow the generator's proof layout (audit finding G2);
    this definition does not state that condition.

    What it does not say: anything about an accumulator carried in the public inputs. That
    second check is a separate conjunct of the full verdict (docs/SPEC.md §2.3). -/
def AcceptsProof (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (cd : Bytes) : Prop :=
  ∃ (π : Bytes) (inst : Array (Fr p)),
    verify (Gₜ := Gₜ) E H F params vk inst π = .ok () ∧
    repack (Gₜ := Gₜ) E H F vk inst π = some cd

/-- At Keccak, `verify` is the port's `verifyNative`, by `rfl`. -/
theorem verify_keccak (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (π : Bytes) :
    verify (Gₜ := Gₜ) E keccak256 F params vk inst π
      = verifyNative (Gₜ := Gₜ) E F params vk inst π := rfl

/-- At Keccak, `readMsgs` is the port's `decodeRust`, by `rfl`; this is what lets
    `acceptsProof_keccak_iff` be stated with `decodeRust`. -/
theorem readMsgs_keccak (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes) :
    readMsgs (Gₜ := Gₜ) E keccak256 F vk inst π = decodeRust (Gₜ := Gₜ) E F vk inst π := rfl

/-- `verify` is the shared composition `verifyShape` (run `prepare`, require every byte
    read, check the pairing) on the run from `Transcript.initWithHash H π`. The hash-generic
    form of the port's `verifyNative_eq_verifyShape`; used in `verify_iff_msgs`. -/
theorem verify_eq_verifyShape (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (π : Bytes) :
    verify (Gₜ := Gₜ) E H F params vk inst π
      = verifyShape params ((prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
          (Transcript.initWithHash H π)) := by
  unfold verify verifyShape
  dsimp only []

/-- `readMsgs` returns `ms` exactly when the run of `prepare` from
    `Transcript.initWithHash H π` succeeds, reads every byte of `π`, and its read log decodes
    record by record (`logDispatch`) to `ms`.

    The hash-generic form of the port's `decodeRust_some` (the `→` direction) and
    `decodeRust_eq_mapM` (the `←` direction), which are stated for `decodeRust` and so only
    at Keccak. Used in `verify_iff_msgs`. -/
theorem readMsgs_eq_some_iff (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes)
    (ms : List (Msg (Fr p) G₁)) :
    readMsgs (Gₜ := Gₜ) E H F vk inst π = some ms ↔
      ∃ g t, (prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
          (Transcript.initWithHash H π) = .ok (g, t) ∧ t.pos = t.buffer.size ∧
        t.log.toList.mapM (logDispatch E) = some ms := by
  -- Strategy: case on the run. An error makes `readMsgs` `none`; a success `(g, t)` makes it
  -- `none` when bytes are left over and otherwise the log's `mapM`, whose per-record
  -- function is `logDispatch E` by definition.
  unfold readMsgs
  cases hrun : (prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
      (Transcript.initWithHash H π) with
  | error e =>
      simp only [Except.toOption, Bind.bind, Option.bind]
      constructor
      · intro h; cases h
      · rintro ⟨g, t, h, -⟩; cases h
  | ok q =>
      obtain ⟨g, t⟩ := q
      simp only [Except.toOption, Bind.bind, Option.bind]
      by_cases hne : t.buffer.size ≠ t.pos
      · rw [ite_eq_left hne]
        constructor
        · intro h; cases h
        · rintro ⟨g', t', h, hpos, -⟩
          cases h
          exact absurd hpos.symm hne
      · rw [ite_eq_right hne]
        constructor
        · intro h
          exact ⟨g, t, rfl, by omega, h⟩
        · rintro ⟨g', t', h, -, hmap⟩
          cases h
          exact hmap

/-- **The Rust verifier and the message-level verifier agree, for every hash.**

    * Statement: for every transcript hash `H`, the Rust verifier `verify` accepts the native
      proof `π` for the public inputs `inst` exactly when `readMsgs` reads a message list `ms`
      from `π` (so the reading succeeds and consumes all of `π`) and the message-level
      verifier `verifyMsgs`, with the same hash `H`, accepts `ms`.
    * Hypothesis `hc`: the compressed encoding is canonical (a point read from bytes
      re-compresses to those bytes). Without it the messages read from `π` need not
      re-serialise to `π`, and `verifyMsgs`, which re-serialises, could run on other bytes and
      disagree with `verify` (the port's `fold_lemma_refutesNonRoundtrip`,
      `Exec/TranscriptLog.lean`, exhibits the failure shape). Nothing is assumed of `H`:
      the equivalence holds for a hash that is constant, or not collision resistant.
    * Does not say: that `verifyMsgs` accepts only lists of this form, which kinds of message
      `ms` contains, or that the shape of `ms` (its kinds and length) is the same for every
      `H`; that is a separate question, not settled in this file.
    * Where: here, next to the definitions it is about. Its run-level form is
      `Midfall.Lowering.verifyShape_iff_msgs_hash` (`Exec/NativeIffMsgs.lean`).
    * Used by: `acceptsProof_iff`. -/
theorem verify_iff_msgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (π : Bytes) (hc : E.g1.compressedRoundtrip) :
    verify (Gₜ := Gₜ) E H F params vk inst π = .ok () ↔
    ∃ ms, readMsgs (Gₜ := Gₜ) E H F vk inst π = some ms ∧
      verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok () := by
  -- Strategy: rewrite both Reference definitions into their run-level form
  -- (`verify_eq_verifyShape`, `readMsgs_eq_some_iff`) and apply the run-level theorem.
  rw [verify_eq_verifyShape, verifyShape_iff_msgs_hash (p := p) E H F params vk inst π hc]
  simp only [readMsgs_eq_some_iff]

/-- **The verdict in message form**, for every hash.

    * Statement: for every transcript hash `H`, the Rust verifier accepts the proof that `cd`
      carries exactly when there are a native proof `π`, public inputs `inst` and a message
      list `ms` such that `ms` is what the verifier reads from `π` (`readMsgs`), the
      message-level verifier `verifyMsgs` with the same `H` accepts `ms`, and `cd` is the
      contract encoding of `ms` and `inst`.
    * Hypothesis `hc`: the compressed encoding is canonical; it is the hypothesis of
      `verify_iff_msgs`, for the same reason. Nothing is assumed of `H`.
    * Does not say: that `π` is determined by `cd` (it is not needed: `π` is existential on
      both sides), nor anything about the accumulator check of the full verdict
      (docs/SPEC.md §2.3).
    * Used by: `acceptsProof_keccak_iff` and `accepts_iff` (`Accepts.lean`); meant for the
      algebra theorem (not written yet), whose stages speak of messages and never of native
      bytes. -/
theorem acceptsProof_iff (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (cd : Bytes)
    (hc : E.g1.compressedRoundtrip) :
    AcceptsProof (Gₜ := Gₜ) E H F params vk cd ↔
      ∃ (π : Bytes) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
        readMsgs (Gₜ := Gₜ) E H F vk inst π = some ms ∧
        verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok () ∧
        cd = calldataOf E.g1 ms (inst.toList.map frWord) := by
  -- Strategy: both directions go through `verify_iff_msgs`. The message list that theorem
  -- produces is `readMsgs`'s, which is also the one `repack` encodes.
  constructor
  · rintro ⟨π, inst, hv, hr⟩
    obtain ⟨ms, hms, hok⟩ := (verify_iff_msgs (Gₜ := Gₜ) E H F params vk inst π hc).mp hv
    refine ⟨π, inst, ms, hms, hok, ?_⟩
    simp only [repack, hms, Option.map_some, Option.some.injEq] at hr
    exact hr.symm
  · rintro ⟨π, inst, ms, hms, hok, rfl⟩
    refine ⟨π, inst, ?_, ?_⟩
    · exact (verify_iff_msgs (Gₜ := Gₜ) E H F params vk inst π hc).mpr ⟨ms, hms, hok⟩
    · simp only [repack, hms, Option.map_some]

/-- **The verdict in message form** (at Keccak).

    * Statement: the Rust verifier accepts the proof that `cd` carries exactly when there are
      public inputs and a message list such that `cd` is their contract encoding, the message
      list is what the verifier reads from some native proof, and the message-level verifier
      `verifyMsgs` accepts it.
    * Hypothesis `hc`: the compressed encoding is canonical. Without it the messages read
      from `π` need not re-serialise to `π`, and `verifyMsgs`, which re-serialises, could
      disagree with `verify`.
    * Does not say: anything that `acceptsProof_iff` (every hash) does not; this is its
      instance at `H = keccak256`, with `readMsgs` spelled as the port's `decodeRust`
      (`readMsgs_keccak`).
    * Used by: nothing in the tree at present; meant for the algebra theorem, whose stages
      speak of messages and never of native bytes. -/
theorem acceptsProof_keccak_iff (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (cd : Bytes)
    (hc : E.g1.compressedRoundtrip) :
    AcceptsProof (Gₜ := Gₜ) E keccak256 F params vk cd ↔
      ∃ (π : Bytes) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
        decodeRust (Gₜ := Gₜ) E F vk inst π = some ms ∧
        verifyMsgs (Gₜ := Gₜ) E keccak256 F params vk inst ms = .ok () ∧
        cd = calldataOf E.g1 ms (inst.toList.map frWord) :=
  acceptsProof_iff (Gₜ := Gₜ) E keccak256 F params vk cd hc

end Midfall.Reference
