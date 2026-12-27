import MidfallSecurity.Statements
import MidfallSecurity.Abstract.Refinement

/-!
# Code.Canonical: one accepted encoding per proof (T11)

## Purpose
SECURITY-SPEC §7.8, claim T11 (`Statements.CanonicalProof`): an accepted native proof has exactly
the length the key fixes, and two accepted proofs that carry the same messages are the same bytes.
It rules out malleability at the byte level. Layer: the code properties of phase 6 (DELEGATION
W6.4), on top of layer A's `verify_iff_scheduled` (M0).

## Main definitions
* `slotIsPoint`, `msgIsPoint`: whether a wire slot (a message) holds a curve point, not a scalar.
* `pointSchedule`: the main package's read schedule `schedule vk F`, written as one flag per
  message, "point" or "scalar". It is the instantiation of the `Layers` field `schedule` that
  T11 is proved for; `msgIsPoint` is the matching instantiation of the field `slot`.

## Main statements
* `map_msgIsPoint_iff`: the flag form of the slot condition is the main package's.
* `widths_eq_pointSchedule`: the native width of a list of slots (48 bytes per point, 32 per
  scalar) is the sum T11 writes.
* `msgWire_inj`, `msgsWire_inj`: among message lists of one slot pattern, the wire bytes
  determine the messages (codec laws, a scalar fits in 32 bytes).
* `accepted_size`: an accepted proof is as long as its schedule says.
* `accepted_eq_of_readMsgs`: two accepted proofs whose read messages agree are equal.
* `scheduled_msgs_unique`: the messages T1 attaches to an accepted proof are unique.
* `canonicalProof`: T11 itself, for every `Layers` record whose `schedule` is `pointSchedule`.

## Proof strategy
The length: `verify_iff_scheduled` writes an accepted `π` as `msgsWire E ms` with `ms` of the
key's slots; `msgsWire_size` (main package) gives the size as `widths (schedule vk F)`, which
`widths_eq_pointSchedule` rewrites into T11's sum. The equality: `verify_iff_msgs` gives that the
verifier reads some message list from each accepted proof (`readMsgs π = some ms`), and
`msgsWire_eq_of_readMsgs` says that the wire form of the messages read is the proof itself. Two
proofs with the same read messages are then both `msgsWire E ms`. That step uses the decoder-first
codec law (`compressedRoundtrip`: a point read from 48 bytes re-encodes to the same 48 bytes),
not the injectivity of `msgsWire`; injectivity (encoder-first laws) is the converse, used by
`scheduled_msgs_unique`.

## Assumptions
None beyond the hypotheses: `EnvOk` (codec laws, `p ≤ 2^256`, no dummy queries) and Core's
`KeyShape` (for its field `PointSetsFixed`).

## References
SECURITY-SPEC §7.8 (T11), §7.1 (T1); DELEGATION.md W6.4; chapter
`docs/security/L-encoding.md`. Rust: `proofs/src/transcript/implementors.rs:284-334` (the point
and scalar `read`/`to_bytes`), `proofs/solidity-verifier/src/test.rs:362-373` (`verify`).
-/

set_option autoImplicit false

namespace Midfall.Security.Code

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ### The schedule as point flags -/

/-- A wire slot holds a point (`true`) or a scalar (`false`). The `Layers` record speaks of
    slots as Booleans; the main package's `WireSlot` has the two constructors `g1` and `fr`. -/
def slotIsPoint : WireSlot → Bool
  | .g1 => true
  | .fr => false

/-- The flag of a message: `true` for a point, `false` for a scalar. The instantiation of the
    `Layers` field `slot` that matches `pointSchedule`. -/
def msgIsPoint (m : Msg (Fr p) G₁) : Bool := slotIsPoint (Msg.slot m)

/-- **The concrete schedule of T11**: the main package's read schedule `schedule vk F`
    (`Gen/Plan/Schedule.lean`: the commitments, the evaluations, the opening), as point flags.
    It does not depend on the public inputs: their number changes no read (the instance values
    are absorbed, not read). The instantiation of the `Layers` field `schedule`. -/
def pointSchedule (vk : VerifyingKey (Fr p) G₁) (F : Features) (_inst : Array (Fr p)) :
    List Bool :=
  (schedule vk F).map slotIsPoint

omit [Fact (Nat.Prime p)] in
/-- The flags determine the slots: `slotIsPoint` is injective, so flag lists agree exactly when
    the slot lists do. Used to move between T1's `ms.map L.slot = L.schedule …` and the main
    package's `ms.map Msg.slot = schedule vk F`. -/
theorem map_slotIsPoint_inj {K K' : List WireSlot}
    (h : K.map slotIsPoint = K'.map slotIsPoint) : K = K' := by
  refine List.map_injective_iff.2 ?_ h
  intro a b hab
  cases a <;> cases b <;> first | rfl | cases hab

omit [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
/-- T1's slot condition, written with the flags (`ms.map msgIsPoint = pointSchedule vk F inst`),
    is the main package's (`ms.map Msg.slot = schedule vk F`). For the assembly: with
    `L.slot := msgIsPoint` and `L.schedule := pointSchedule`, T1's existential is layer A's
    `verify_iff_scheduled`. -/
theorem map_msgIsPoint_iff (vk : VerifyingKey (Fr p) G₁) (F : Features) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) :
    ms.map msgIsPoint = pointSchedule vk F inst ↔ ms.map Msg.slot = schedule vk F := by
  -- `msgIsPoint` is `slotIsPoint ∘ Msg.slot`; the flags determine the slots.
  have h : ms.map msgIsPoint = (ms.map Msg.slot).map slotIsPoint := by
    rw [List.map_map]; rfl
  rw [h, pointSchedule]
  exact ⟨map_slotIsPoint_inj, fun h' => by rw [h']⟩

/-- The native width of a slot list, 48 bytes per point and 32 per scalar (`widths`, from the
    widths `slotWidth` the transcript reads), is the sum T11 writes over the point flags. Used by
    `accepted_size`. -/
theorem widths_eq_pointSchedule (K : List WireSlot) :
    widths K = ((K.map slotIsPoint).map (fun isPoint => if isPoint then 48 else 32)).sum := by
  -- Induction on the list; each slot contributes its width on both sides.
  induction K with
  | nil => rfl
  | cons s K ih =>
    simp only [widths, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases s <;> rfl

/-! ### The wire bytes determine the messages -/

/-- **One message.** Two messages of one slot with the same wire bytes are equal: a point by the
    encoder-first law of the 48-byte form (`ofCompressed_toCompressed`), a scalar because its
    32-byte little-endian repr reads back (`frOfRepr_frToRepr`, needs `p ≤ 2^256`). Used by
    `msgsWire_inj`. -/
theorem msgWire_inj (E : VerifierEnv p G₁ G₂ Gₜ) (hc : Midfall.Assumptions.G1CodecLaws E.g1)
    (hp : p ≤ 2 ^ 256) {m m' : Msg (Fr p) G₁} (hs : Msg.slot m = Msg.slot m')
    (h : msgWire E m = msgWire E m') : m = m' := by
  -- Strategy: case on the two messages; mixed slots contradict `hs`; otherwise apply the
  -- decoder to both sides of `h` and use the encoder-first law.
  cases m with
  | g1 Q =>
    cases m' with
    | g1 Q' =>
      have h2 := congrArg E.g1.ofCompressed? h
      simp only [msgWire, hc.ofCompressed_toCompressed, Option.some.injEq] at h2
      rw [h2]
    | fr _ => cases hs
  | fr s =>
    cases m' with
    | g1 _ => cases hs
    | fr s' =>
      have h2 := congrArg (frOfRepr? (p := p)) h
      simp only [msgWire, Midfall.Assumptions.frOfRepr_frToRepr hp, Option.some.injEq] at h2
      rw [h2]

/-- Two byte strings split at equal-length prefixes: `a ++ b = a' ++ b'` with `a`, `a'` of one
    size gives `a = a'` and `b = b'`. Used by `msgsWire_inj` and in `Code/InputsBound.lean`. -/
theorem bytes_append_inj {a b a' b' : Bytes} (h : a ++ b = a' ++ b') (hs : a.size = a'.size) :
    a = a' ∧ b = b' := by
  -- Pass to the lists of bytes (`bytesToNats`), split there (`List.append_inj`), come back.
  have hl := congrArg Generator.bytesToNats h
  rw [bytesToNats_append, bytesToNats_append] at hl
  obtain ⟨h1, h2⟩ := List.append_inj hl (by rw [bytesToNats_length, bytesToNats_length, hs])
  exact ⟨bytesToNats_inj h1, bytesToNats_inj h2⟩

/-- Two byte strings split at equal-length suffixes: `a ++ b = a' ++ b'` with `b`, `b'` of one
    size gives `a = a'` and `b = b'`. Used in `Code/InputsBound.lean` (a state followed by a
    block of known size). -/
theorem bytes_append_inj_right {a b a' b' : Bytes} (h : a ++ b = a' ++ b')
    (hs : b.size = b'.size) : a = a' ∧ b = b' := by
  -- As `bytes_append_inj`, with `List.append_inj'` (lengths of the right parts).
  have hl := congrArg Generator.bytesToNats h
  rw [bytesToNats_append, bytesToNats_append] at hl
  obtain ⟨h1, h2⟩ := List.append_inj' hl (by rw [bytesToNats_length, bytesToNats_length, hs])
  exact ⟨bytesToNats_inj h1, bytesToNats_inj h2⟩

/-- **The wire bytes determine the messages, among lists of one slot pattern.**
    * In words: two message lists with the same point/scalar pattern and the same native wire
      bytes (`msgsWire`: 48 compressed bytes per point, 32 little-endian bytes per scalar) are
      the same list.
    * Hypotheses: `hc`, the codec laws (the encoder-first law of the 48-byte form is the one
      used, and the width law to split); `hp`, `p ≤ 2^256`, so a scalar's repr is not cut;
      `hs`, one slot pattern. Without `hs` the codec laws do not suffice: two points and three
      scalars both take 96 bytes, and no law relates the bytes of a compressed point to those
      of a scalar repr (the contract bytes have the same gap, `calldataOf_inj_of_slots`).
    * Does not say: that the bytes determine the slot pattern (the key does, `accepted_size`).
    * Used by: `scheduled_msgs_unique`. -/
theorem msgsWire_inj (E : VerifierEnv p G₁ G₂ Gₜ) (hc : Midfall.Assumptions.G1CodecLaws E.g1)
    (hp : p ≤ 2 ^ 256) :
    ∀ (ms ms' : List (Msg (Fr p) G₁)), ms.map Msg.slot = ms'.map Msg.slot →
      msgsWire E ms = msgsWire E ms' → ms = ms'
  | [], [], _, _ => rfl
  | [], _ :: _, hs, _ => by cases hs
  | _ :: _, [], hs, _ => by cases hs
  | m :: ms, m' :: ms', hs, h => by
    -- Strategy: split off the first message (its width is its slot's, so the split is at the
    -- same place on both sides), invert it with `msgWire_inj`, recurse on the rest.
    simp only [List.map_cons, List.cons.injEq] at hs
    rw [msgsWire_cons, msgsWire_cons] at h
    obtain ⟨h1, h2⟩ := bytes_append_inj h (by
      rw [msgWire_size hc.compressedWidth, msgWire_size hc.compressedWidth, hs.1])
    rw [msgWire_inj E hc hp hs.1 h1, msgsWire_inj E hc hp ms ms' hs.2 h2]

/-! ### T11 -/

/-- **An accepted proof is as long as its schedule says.**
    * In words: if the Reference verifier accepts `π`, then `π` has 48 bytes for every point and
      32 for every scalar of the key's read schedule, and nothing else.
    * Hypotheses: `EnvOk` (the codec's width law, and the conditions of `verify_iff_scheduled`);
      `PointSetsFixed` (otherwise the number of opening scalars could depend on `x`, and the
      length on the hash).
    * Does not say: that a proof of that length is accepted.
    * Used by: `canonicalProof`. -/
theorem accepted_size (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (hE : EnvOk E F)
    (hF : PointSetsFixed vk F) (inst : Array (Fr p)) (π : Bytes)
    (h : verify (Gₜ := Gₜ) E H F params vk inst π = .ok ()) :
    π.size = ((pointSchedule vk F inst).map (fun isPoint => if isPoint then 48 else 32)).sum := by
  -- Strategy: `verify_iff_scheduled` gives `π = msgsWire E ms` with `ms` of the key's slots;
  -- `msgsWire_size` and `widths_eq_pointSchedule` compute the size.
  obtain ⟨ms, rfl, hms, -⟩ :=
    (Abstract.verify_iff_scheduled E H F params vk hE hF inst π).1 h
  rw [msgsWire_size hE.codec.compressedWidth, hms, widths_eq_pointSchedule]
  rfl

/-- **Two accepted proofs that carry the same messages are the same bytes.**
    * In words: if the Reference verifier accepts `π` and `π'` for the same key and public
      inputs, and reads the same messages from both, then `π = π'`.
    * Hypotheses: `hc`, the decoder-first law of the 48-byte form (`compressedRoundtrip`): a
      point read from bytes re-encodes to those bytes. Without it two encodings of one point
      would be read as the same message (the port's `fold_lemma_refutesNonRoundtrip`,
      `Exec/TranscriptLog.lean`, has the shape of the failure). The scalar half needs nothing:
      `frOfRepr?` itself rejects a non-canonical repr.
    * Does not say: that the messages determine the challenges' uses, nor anything about two
      proofs with different messages (simulation extractability, out of scope).
    * Used by: `canonicalProof`. -/
theorem accepted_eq_of_readMsgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (hc : E.g1.compressedRoundtrip) (inst : Array (Fr p)) (π π' : Bytes)
    (h : verify (Gₜ := Gₜ) E H F params vk inst π = .ok ())
    (hr : readMsgs (Gₜ := Gₜ) E H F vk inst π = readMsgs (Gₜ := Gₜ) E H F vk inst π') :
    π = π' := by
  -- Strategy: the accepted `π` is read as some `ms` (`verify_iff_msgs`); so is `π'`, by `hr`;
  -- the wire form of `ms` is each of them (`msgsWire_eq_of_readMsgs`).
  obtain ⟨ms, hms, -⟩ := (verify_iff_msgs E H F params vk inst π hc).1 h
  rw [← msgsWire_eq_of_readMsgs E H F vk inst π ms hc hms,
    ← msgsWire_eq_of_readMsgs E H F vk inst π' ms hc (hr ▸ hms)]

/-- **The messages of an accepted proof are unique.**
    * In words: if an accepted `π` is the wire form of two message lists of the key's schedule,
      the two lists are equal. So the `ms` of T1 (`Statements.Refinement`, and layer A's
      `verify_iff_scheduled`) is determined by `π`; and two accepted proofs are equal exactly
      when their messages are.
    * Hypotheses: `EnvOk` (the encoder-first codec law and `p ≤ 2^256`, through
      `msgsWire_inj`).
    * Does not say: that `π` is accepted (it is not used; it holds of any bytes).
    * Used by: nothing yet; offered to the assembly of T1 (`Layers.ofLayers`). -/
theorem scheduled_msgs_unique (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (hE : EnvOk E F) (ms ms' : List (Msg (Fr p) G₁))
    (hms : ms.map Msg.slot = schedule vk F) (hms' : ms'.map Msg.slot = schedule vk F)
    (h : msgsWire E ms = msgsWire E ms') : ms = ms' :=
  msgsWire_inj E hE.codec hE.small ms ms' (hms.trans hms'.symm) h

/-- **T11, one accepted encoding per proof** (`Statements.CanonicalProof`), for every `Layers`
    record whose `schedule` is the main package's schedule (`pointSchedule`).
    * In words: an accepted proof has exactly the length the key fixes (48 bytes per point, 32
      per scalar, in the order of `schedule vk F`), and two accepted proofs from which the
      verifier reads the same messages are the same bytes.
    * Hypotheses: `hL`, the instantiation. `CanonicalProof` reads only the field `schedule` of
      the record; for another schedule the length claim would be about a different list.
      `EnvOk` and `KeyShape` are the statement's own.
    * Does not say: that a different accepted proof of the same statement cannot be made from
      this one by changing the messages (simulation extractability, out of scope).
    * Used by: the assembly of `Statements.Code`. -/
theorem canonicalProof (L : Layers p G₁ G₂ Gₜ) (hL : L.schedule = pointSchedule) :
    Statements.CanonicalProof L := by
  intro E H F params vk hE hk inst π π' h
  exact ⟨hL ▸ accepted_size E H F params vk hE hk.pointSets inst π h,
    fun _ hr => accepted_eq_of_readMsgs E H F params vk hE.codec.compressedRoundtrip inst π π' h hr⟩

end Midfall.Security.Code
