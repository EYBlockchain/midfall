import Midfall.Proofs.Algebra.Schedule.Opening

/-!
# Midfall.Proofs.Algebra.Schedule.Facts: the three facts about the read schedule

## Purpose
The contract gets a list of points and scalars as calldata, at positions the key fixes. The Rust
verifier gets proof bytes and takes messages from them one by one. The algebra proof compares the
two on a message list, and for that it needs to know that the verifier reads exactly the messages
of the key's schedule (`Midfall/Gen/Plan/Schedule.lean`). This file states that in the three forms
the algebra proof uses, and proves them from the one walk of `Opening.lean`. Algebra layer
(docs/SPEC.md §3).

## Main definitions
* `SchedRead`, `SchedWire`, `SchedPrefix`: the three facts, for an arbitrary list of kinds `K` and
  an arbitrary cut. `SchedWireVia`: the second one for the verifier with another way to compute the
  partial products of a lookup.

## Main statements
* `schedRead_schedule`: every complete read has the kinds of `schedule vk F`.
* `schedWire_schedule`: a message list of these kinds on which the message-level run succeeds is
  read back from its wire bytes. `schedWireVia_schedule` is the general form.
* `readMsgsVia_scheduled`: a complete read has these kinds and encodes back to the proof, whatever
  way the partial products of a lookup are computed.
* `schedPrefix_schedule`: on such wire bytes, the first half of the run reads the first
  `scheduleCut vk F` messages.
* `readKindsDetermined_schedule`, `readKindsPrefix_schedule`: two of the three schedule hypotheses
  of `Midfall/Spec/Exclusions.lean`, as consequences. The third is in `Replay.lean`.

## Proof strategy
`run_reads` says that a successful run has recorded consecutive slices of the proof, with the
widths of `commitReads ++ evalReads ++ openReads n`. What remains is about slices only.
* From the slices to the kinds (`Records.slots`): the log decodes a slice of width 48 as a point
  and one of width 32 as a scalar, so the decoded messages have the kinds. This gives the first
  fact, with `n` replaced by the key's number of point sets.
* From the kinds to the slices (`Records.decode_wire`): on the wire bytes of a message list, the
  slices with the widths of its kinds are the encodings of its messages, one after the other, and
  decoding an encoding gives the message back. This gives the other two facts. For the second one
  the end of the bytes fixes `n`: the run stops exactly there, so the widths agree.

## Assumptions
Hypotheses of the theorems, each explained where it is stated: the dummy queries are off,
`PointSetsFixed vk F` (a computation on the key), `p ≤ 2^256`, and the laws of the point codec
(`G1CodecLaws`), of which two are used: the 48-byte width of the compressed form, and that decoding
the compressed form of a point gives the point. `Codec.lean` in this folder shows that the second
fact is false without the latter.

## References
docs/SPEC.md §2.3, §2.5, §3; `Midfall/Spec/Exclusions.lean` (the uses).
-/

set_option autoImplicit false

namespace Midfall.Reference.Schedule

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.Proofs (bind_ok)
open Midfall.Proofs.ZeroSafe (prepareMsgsVia_rust readMsgsVia_rust readMsgsVia_eq_some_iff)

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ### The statements -/

/-- **Fact 1.** Every complete read of the verifier has the kinds `K`: if the verifier reads the
    proof `π` to the end as the messages `ms`, position by position `ms` has the kinds of `K`. -/
def SchedRead (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (K : List WireSlot) : Prop :=
  ∀ (inst : Array (Fr p)) (π : Bytes) (ms : List (Msg (Fr p) G₁)),
    readMsgs (Gₜ := Gₜ) E H F vk inst π = some ms → ms.map Msg.slot = K

/-- **Fact 2.** A message list of kinds `K` on which the message-level run succeeds is what the
    verifier reads from its wire bytes. -/
def SchedWire (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (K : List WireSlot) : Prop :=
  ∀ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (g : DualMSM (Fr p) G₁ G₂ Gₜ),
    ms.map Msg.slot = K → prepareMsgs (Gₜ := Gₜ) E H F vk inst ms = .ok g →
    readMsgs (Gₜ := Gₜ) E H F vk inst (msgsWire E ms) = some ms

/-- **Fact 2 for the verifier with a given way to compute the partial products** of a lookup
    (`Midfall/Reference/ZeroSafe.lean`): the same sentence, with `prepareMsgsVia` and
    `readMsgsVia`. -/
def SchedWireVia (chunkPartials : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (K : List WireSlot) : Prop :=
  ∀ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (g : DualMSM (Fr p) G₁ G₂ Gₜ),
    ms.map Msg.slot = K → prepareMsgsVia (Gₜ := Gₜ) chunkPartials E H F vk inst ms = .ok g →
    readMsgsVia (Gₜ := Gₜ) chunkPartials E H F vk inst (msgsWire E ms) = some ms

/-- **Fact 3.** On the wire bytes of a message list of kinds `K`, the first half of the run, if it
    succeeds, has read exactly the first `k₁` messages. -/
def SchedPrefix (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (K : List WireSlot) (k₁ : Nat) : Prop :=
  ∀ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (tr : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript),
    ms.map Msg.slot = K →
    runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁) →
    t₁.log.toList.mapM (logDispatch E) = some (ms.take k₁)

/-! ### From slices to kinds -/

/-- The decoder of one record gives a message of the kind that has the record's width. -/
theorem logDispatch_slot {E : VerifierEnv p G₁ G₂ Gₜ} {s : WireSlot} {b : Bytes}
    {m : Msg (Fr p) G₁} (h : logDispatch E (slotWidth s, b) = some m) : Msg.slot m = s := by
  cases s with
  | g1 =>
      rw [slotWidth, logDispatch_at_g1] at h
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
  | fr =>
      rw [slotWidth, logDispatch_at_fr] at h
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl

/-- **Slices with the widths of `K` decode to messages of the kinds `K`**, when they decode. -/
theorem Records.slots {E : VerifierEnv p G₁ G₂ Gₜ} {buf : Bytes} {i j : Nat} {K : List WireSlot}
    {recs : List (Nat × Bytes)} (h : Records buf i K recs j) :
    ∀ {ms : List (Msg (Fr p) G₁)}, recs.mapM (logDispatch E) = some ms → ms.map Msg.slot = K := by
  induction h with
  | nil => intro ms h; rw [List.mapM_nil] at h; cases h; rfl
  | cons hb _ ih =>
      intro ms h
      rw [List.mapM_cons] at h
      obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ms', hms, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      rw [List.map_cons, logDispatch_slot hm, ih hms]

/-! ### From kinds to slices -/

/-- The wire bytes of a list are those of its first message, then those of the others. -/
theorem msgsWire_cons (E : VerifierEnv p G₁ G₂ Gₜ) (m : Msg (Fr p) G₁)
    (ms : List (Msg (Fr p) G₁)) : msgsWire E (m :: ms) = msgWire E m ++ msgsWire E ms := by
  have key : ∀ (ms : List (Msg (Fr p) G₁)) (acc : Bytes),
      ms.foldl (fun acc m => ByteArray.append acc (msgWire E m)) acc = acc ++ msgsWire E ms := by
    intro ms
    induction ms with
    | nil => intro acc; exact ByteArray.append_empty.symm
    | cons m ms ih =>
        intro acc
        rw [List.foldl_cons, ih]
        have h : msgsWire E (m :: ms) = ByteArray.append Bytes.empty (msgWire E m) ++
            msgsWire E ms := by
          unfold msgsWire
          rw [List.foldl_cons]
          exact ih _
        rw [h, show ByteArray.append Bytes.empty (msgWire E m) = msgWire E m from
          ByteArray.empty_append, ← ByteArray.append_assoc]
        rfl
  unfold msgsWire
  rw [List.foldl_cons, key]
  exact congrArg (· ++ msgsWire E ms) ByteArray.empty_append

/-- A message has the width of its kind. For a point this is the codec's width law. -/
theorem msgWire_size {E : VerifierEnv p G₁ G₂ Gₜ}
    (hw : ∀ Q : G₁, (E.g1.toCompressed Q).size = g1CompressedWidth) (m : Msg (Fr p) G₁) :
    (msgWire E m).size = slotWidth (Msg.slot m) := by
  cases m with
  | g1 Q => exact hw Q
  | fr x => exact Assumptions.frToRepr_size x

/-- The wire bytes are as long as the kinds say. -/
theorem msgsWire_size {E : VerifierEnv p G₁ G₂ Gₜ}
    (hw : ∀ Q : G₁, (E.g1.toCompressed Q).size = g1CompressedWidth) (ms : List (Msg (Fr p) G₁)) :
    (msgsWire E ms).size = widths (ms.map Msg.slot) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      rw [msgsWire_cons, ByteArray.size_append, msgWire_size hw, ih]
      simp [widths]

/-- **Decoding an encoded message gives the message**, for points by the encoder-first law of the
    compressed form, for scalars because a canonical scalar fits in its 32 bytes. -/
theorem logDispatch_msgWire {E : VerifierEnv p G₁ G₂ Gₜ} (hp : p ≤ 2 ^ 256)
    (he : ∀ Q : G₁, E.g1.ofCompressed? (E.g1.toCompressed Q) = some Q) (m : Msg (Fr p) G₁) :
    logDispatch E (slotWidth (Msg.slot m), msgWire E m) = some m := by
  cases m with
  | g1 Q =>
      show logDispatch E (g1CompressedWidth, E.g1.toCompressed Q) = _
      rw [logDispatch_at_g1, he]; rfl
  | fr x =>
      show logDispatch E (32, frToRepr x) = _
      rw [logDispatch_at_fr, Assumptions.frOfRepr_frToRepr hp]; rfl

/-- The slice between a front and a rest is what stands there. -/
theorem bytesTake_middle (a b c : Bytes) : bytesTake (a ++ (b ++ c)) a.size b.size = some b := by
  have h := Midfall.bytesTake_append_right a (b ++ c) 0 b.size
    (by rw [ByteArray.size_append]; omega)
  rw [Nat.add_zero] at h
  rw [h, Midfall.bytesTake_append_left b c 0 b.size (by omega)]
  unfold bytesTake
  rw [ite_eq_left (by omega)]
  congr 1
  apply ByteArray.ext
  show b.data.extract 0 (0 + b.size) = b.data
  rw [Nat.zero_add]
  exact Array.extract_size

/-- **On the wire bytes of `ms`, slices with the widths of a prefix of its kinds are the encodings
    of its first messages, and decode to them.** The front `a` is what was read before. -/
theorem Records.decode_wire {E : VerifierEnv p G₁ G₂ Gₜ} (hp : p ≤ 2 ^ 256)
    (hw : ∀ Q : G₁, (E.g1.toCompressed Q).size = g1CompressedWidth)
    (he : ∀ Q : G₁, E.g1.ofCompressed? (E.g1.toCompressed Q) = some Q) {K₂ : List WireSlot} :
    ∀ {K₁ : List WireSlot} {a : Bytes} {ms : List (Msg (Fr p) G₁)} {recs : List (Nat × Bytes)}
      {j : Nat}, ms.map Msg.slot = K₁ ++ K₂ → Records (a ++ msgsWire E ms) a.size K₁ recs j →
      recs.mapM (logDispatch E) = some (ms.take K₁.length) := by
  -- Induction on the kinds. The first slice is the first message's encoding (`bytesTake_middle`);
  -- it moves to the front for the rest.
  intro K₁
  induction K₁ with
  | nil => intro a ms recs j _ h; cases h; rfl
  | cons s K₁ ih =>
      intro a ms recs j hk h
      cases ms with
      | nil => cases hk
      | cons m ms =>
          rw [List.map_cons, List.cons_append, List.cons.injEq] at hk
          obtain ⟨rfl, hk⟩ := hk
          cases h with
          | cons hb h =>
              rw [msgsWire_cons, ← msgWire_size hw, bytesTake_middle] at hb
              cases hb
              rw [msgsWire_cons, ← ByteArray.append_assoc, ← msgWire_size hw,
                ← ByteArray.size_append] at h
              rw [List.mapM_cons, logDispatch_msgWire hp he, ih hk h]
              rfl

/-! ### The three facts -/

/-- The width of the opening proof grows with the number of point sets. -/
theorem openReads_widths (n : Nat) : widths (openReads n) = 96 + 32 * n := by
  rw [openReads, widths_append, widths_append]
  simp only [widths, List.map_cons, List.map_nil, List.map_replicate, List.sum_cons, List.sum_nil,
    List.sum_replicate, slotWidth, g1CompressedWidth, smul_eq_mul]
  omega

/-- **Fact 1: every complete read of the verifier has the kinds of the key's schedule.**

    In plain words: whatever the proof bytes, the public inputs and the hash, if the verifier reads
    the whole proof, then the messages are points and scalars exactly where `schedule vk F` has
    them.

    * `hE`: the dummy queries are off. With them on the verifier reads extra scalars before the
      opening proof. The statements fix this (docs/SPEC.md §2.3).
    * `hF`: `PointSetsFixed vk F`, a computation on the key. It is needed for the challenge `x = 0`
      only. There all opening points are equal, so a key that opens one polynomial at `x` and
      another one at `ω x` only has one point set at `x = 0` and two otherwise, and the opening
      proof has one scalar less. The hash is arbitrary, so `x = 0` cannot be excluded.
      Every key that opens some polynomial at two rotations satisfies `hF`.
    * Not claimed: that any proof is read to the end.
    * Used by: the message form of `Reference.Accepts` in the algebra proof. -/
theorem schedRead_schedule {E : VerifierEnv p G₁ G₂ Gₜ} (hE : E.dummyQueries = false) (H : Hash)
    {F : Features} {vk : VerifyingKey (Fr p) G₁} (hF : PointSetsFixed vk F) :
    SchedRead E H F vk (schedule vk F) := by
  intro inst π ms h
  obtain ⟨g, t, hrun, -, hmap⟩ := (readMsgs_eq_some_iff E H F vk inst π ms).mp h
  obtain ⟨-, x, n, hn, hrec⟩ := run_reads hE (H := H) (inst := inst) hrun
  rw [hrec.slots hmap, pointSetsAt_eq_count (.inr hF) hn]
  rfl

/-- **Decoded slices encode back to the bytes they stand in.** If `recs` are consecutive slices of
    `buf` from `i` to `j` and they decode to `ms`, then the encodings of `ms`, appended to the first
    `i` bytes of `buf`, are the first `j` bytes.

    Hypothesis `hc`: decompressing a compressed point returns the point. Induction on the slices.
    Used by `readMsgsVia_scheduled`. -/
theorem Records.wire {E : VerifierEnv p G₁ G₂ Gₜ} (hc : E.g1.compressedRoundtrip) {buf : Bytes}
    {i j : Nat} {K : List WireSlot} {recs : List (Nat × Bytes)} (h : Records buf i K recs j) :
    ∀ {ms : List (Msg (Fr p) G₁)}, recs.mapM (logDispatch E) = some ms →
      ms.foldl (fun acc m => ByteArray.append acc (msgWire E m)) (buf.extract 0 i) =
        buf.extract 0 j := by
  induction h with
  | nil => intro ms h; rw [List.mapM_nil] at h; cases h; rfl
  | @cons i j s K b recs hb _ ih =>
      intro ms h
      rw [List.mapM_cons] at h
      obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ms', hms, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have hm' := msgWire_logDispatch (p := p) E hc (slotWidth s, b) m
        (by cases s; exacts [.inr rfl, .inl rfl]) hm
      rw [List.foldl_cons, hm', ← ih hms]
      congr 1
      unfold bytesTake at hb
      split at hb
      · cases hb
        apply ByteArray.ext
        change (buf.extract 0 i ++ (⟨buf.data.extract i (i + slotWidth s)⟩ : ByteArray)).data = _
        rw [ByteArray.data_append, ByteArray.data_extract, ByteArray.data_extract,
          Array.extract_append_extract]
        congr 1
        omega
      · cases hb

/-- **What a complete read is**, whatever way the partial products of a lookup are computed: the
    messages have the kinds of the key's schedule, and their encodings are the proof.

    In plain words: if the verifier reads the proof `π` to its end as `ms`, then `ms` has points and
    scalars exactly where `schedule vk F` has them, and writing `ms` as bytes gives `π` again.

    * `hE`, `hF`: as in `schedRead_schedule`, whose sentence is the first half, for the Rust
      verifier.
    * `hc`: decompressing a compressed point returns the point; for the second half.
    * Not claimed: that any proof is read to the end.
    * Used by `zeroSafe_complete` (`Midfall/Proofs/Algebra/Stages/ZeroSafe.lean`). -/
theorem readMsgsVia_scheduled {chunkPartials : ChunkPartials p} {E : VerifierEnv p G₁ G₂ Gₜ}
    (hE : E.dummyQueries = false) {H : Hash} {F : Features} {vk : VerifyingKey (Fr p) G₁}
    (hF : PointSetsFixed vk F) (hc : E.g1.compressedRoundtrip) {inst : Array (Fr p)} {π : Bytes}
    {ms : List (Msg (Fr p) G₁)}
    (h : readMsgsVia (Gₜ := Gₜ) chunkPartials E H F vk inst π = some ms) :
    ms.map Msg.slot = schedule vk F ∧ msgsWire E ms = π := by
  obtain ⟨g, t, hrun, hpos, hmap⟩ := (readMsgsVia_eq_some_iff chunkPartials E H F vk inst π ms).mp h
  obtain ⟨hbuf, x, n, hn, hrec⟩ := run_readsVia hE (H := H) (inst := inst) hrun
  refine ⟨?_, ?_⟩
  · rw [hrec.slots hmap, pointSetsAt_eq_count (.inr hF) hn]
    rfl
  · have hw := hrec.wire hc hmap
    unfold msgsWire
    have h0 : (Bytes.empty : Bytes) = (Transcript.initWithHash H π).buffer.extract 0 0 := by
      apply ByteArray.ext
      rw [ByteArray.data_extract]
      simp [Bytes.empty]
    rw [h0]
    exact hw.trans (extract_whole π t.pos (by rw [hpos, hbuf]))

/-- **Fact 2: a message list of the scheduled kinds is read back from its wire bytes**, whatever way
    the partial products of a lookup are computed.

    In plain words: encode a list of points and scalars of the kinds `schedule vk F`; if the
    verifier's run on these bytes succeeds, the messages it read are the list. So the message-level
    verifier (`verifyMsgs`) and the byte-level one speak of the same messages.

    * `hE`: the dummy queries are off, as in `schedRead_schedule`.
    * `hp`: a scalar fits in 32 bytes. True for BLS12-381; false for a larger `p`, where the
      32-byte form loses the top of the number.
    * `hc`: the laws of the point codec. Two are used. A compressed point has 48 bytes
      (`compressedWidth`); otherwise the slices are not aligned with the encodings. Decoding the
      compressed form of a point gives the point (`ofCompressed_toCompressed`); otherwise the fact
      is false: a codec may encode the point `B` like the point `A` and never decode to `B`; see
      `not_schedWire_mergeCodec` in `Codec.lean`.
    * No condition on the key: the length of the bytes fixes the number of point sets.
    * Not claimed: that the run succeeds.
    * Used by: the message form of `Reference.Accepts`, from messages to a native proof. -/
theorem schedWireVia_schedule (chunkPartials : ChunkPartials p) {E : VerifierEnv p G₁ G₂ Gₜ}
    (hE : E.dummyQueries = false) (hp : p ≤ 2 ^ 256) (hc : G1CodecLaws E.g1) (H : Hash)
    (F : Features) (vk : VerifyingKey (Fr p) G₁) :
    SchedWireVia chunkPartials E H F vk (schedule vk F) := by
  intro inst ms g hk h
  -- (1) a successful message-level run is a run that ends at the last byte
  unfold prepareMsgsVia at h
  obtain ⟨⟨g', t⟩, hrun, h⟩ := bind_ok h
  obtain ⟨_, hempty, -⟩ := bind_ok h
  have hend : t.pos = t.buffer.size := ((assertEmpty_ok_iff t).mp hempty).symm
  obtain ⟨hbuf, x, n, -, hrec⟩ := run_readsVia hE hrun
  -- (2) the length of the bytes fixes the number of point sets
  have hn : n = pointSetCount vk F := by
    have h1 := hrec.end_eq
    rw [hend, hbuf, msgsWire_size hc.compressedWidth, hk, schedule, widths_append _ (openReads _),
      widths_append _ (openReads _), openReads_widths, openReads_widths] at h1
    omega
  subst hn
  -- (3) the slices are the encodings of the messages
  refine (readMsgsVia_eq_some_iff chunkPartials E H F vk inst _ ms).mpr ⟨g', t, hrun, hend, ?_⟩
  have := Records.decode_wire (K₂ := []) hp hc.compressedWidth hc.ofCompressed_toCompressed
    (a := ByteArray.empty)
    (by rw [hk, List.append_nil]) (by rw [ByteArray.empty_append]; exact hrec)
  rwa [List.take_of_length_le] at this
  rw [← List.length_map (f := Msg.slot), hk]

/-- **Fact 2 for the Rust verifier**: `schedWireVia_schedule` at Rust's way of computing the partial
    products (`prepareMsgsVia_rust`, `readMsgsVia_rust`). The hypotheses are explained there. -/
theorem schedWire_schedule {E : VerifierEnv p G₁ G₂ Gₜ} (hE : E.dummyQueries = false)
    (hp : p ≤ 2 ^ 256) (hc : G1CodecLaws E.g1) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) : SchedWire E H F vk (schedule vk F) := by
  have h := schedWireVia_schedule rustPartials hE hp hc H F vk
  unfold SchedWireVia at h
  rw [prepareMsgsVia_rust, readMsgsVia_rust] at h
  exact h

/-- **Fact 3: the first half of the run reads the first `scheduleCut vk F` messages.**

    In plain words: on the bytes of a list of the scheduled kinds, if the verifier gets through the
    evaluations, what it has read by then are the list's points before the evaluations and the
    evaluations, unchanged.

    * `hp`, `hc`: as in `schedWire_schedule`, for the same reasons.
    * No condition on the key and none on the dummy queries: the first half ends before the
      multi-open, so the number of point sets does not matter, also at `x = 0`.
    * Not claimed: anything about the second half; the whole run may still fail.
    * Used by: lifting the excluded event A1 (`Midfall/Spec/Exclusions.lean`), which is about runs
      that fail right after the first half, from messages to calldata. -/
theorem schedPrefix_schedule {E : VerifierEnv p G₁ G₂ Gₜ} (hp : p ≤ 2 ^ 256)
    (hc : G1CodecLaws E.g1) (H : Hash) (F : Features) (vk : VerifyingKey (Fr p) G₁) :
    SchedPrefix E H F vk (schedule vk F) (scheduleCut vk F) := by
  intro inst ms tr alg t₁ hk h
  obtain ⟨-, recs, hl, hrec, -⟩ := reads_firstHalf E.g1 F vk inst _ _ _ h
  have hlog : t₁.log.toList = recs := by simpa [Transcript.initWithHash] using hl
  rw [hlog]
  exact Records.decode_wire (a := ByteArray.empty) hp hc.compressedWidth
    hc.ofCompressed_toCompressed hk
    (by rw [ByteArray.empty_append]; exact hrec)

/-! ### The schedule hypotheses of the exclusions -/

/-- The first schedule hypothesis of `Midfall/Spec/Exclusions.lean`: two complete reads have the
    same kinds. Hypotheses as in `schedRead_schedule`. -/
theorem readKindsDetermined_schedule {E : VerifierEnv p G₁ G₂ Gₜ} (hE : E.dummyQueries = false)
    (H : Hash) {F : Features} {vk : VerifyingKey (Fr p) G₁} (hF : PointSetsFixed vk F) :
    ReadKindsDetermined E H F vk :=
  fun inst π π' ms ms' h h' => (schedRead_schedule hE H hF inst π ms h).trans
    (schedRead_schedule hE H hF inst π' ms' h').symm

/-- The second one: the kinds of the messages of the first half are a prefix of the kinds of every
    complete read, on any two proofs. No condition on the key. -/
theorem readKindsPrefix_schedule {E : VerifierEnv p G₁ G₂ Gₜ} (hE : E.dummyQueries = false)
    (H : Hash) (F : Features) (vk : VerifyingKey (Fr p) G₁) : ReadKindsPrefix E H F vk := by
  intro inst π π' tr alg t₁ ms₁ ms' h₁ hmap₁ h
  obtain ⟨-, recs, hl, hrec, -⟩ := reads_firstHalf E.g1 F vk inst _ _ _ h₁
  have hlog : t₁.log.toList = recs := by simpa [Transcript.initWithHash] using hl
  rw [hlog] at hmap₁
  obtain ⟨g, t, hrun, -, hmap⟩ := (readMsgs_eq_some_iff E H F vk inst π' ms').mp h
  obtain ⟨-, x, n, -, hrec'⟩ := run_reads hE (H := H) (inst := inst) hrun
  rw [hrec.slots hmap₁, hrec'.slots hmap]
  exact List.prefix_append _ _

end Midfall.Reference.Schedule
