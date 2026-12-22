import Midfall.Proofs.Algebra.Schedule.Facts

/-!
# Midfall.Proofs.Algebra.Schedule.Replay: the first half of a run depends only on what it read

## Purpose
Two of the three excluded events of `Midfall/Spec/Exclusions.lean`, A1 (a lookup input has a zero
denominator) and A3 (two wrong pairing equations cancel), are claimed to happen only on calls that
the Rust verifier does not accept. `Exclusions.lean` proves this from three hypotheses on the read
schedule. `Facts.lean` proves two of them for the port; this file proves the third
(`PrefixRunDetermined`) and states both consequences without schedule hypotheses. Algebra layer
(docs/SPEC.md §3).

## Main definitions
None.

## Main statements
* `prefixRunDetermined_schedule`: if two proofs begin with the same messages, and the first half of
  the run on one of them reads just these, then the first half of the run on the other one gives
  the same trace and the same evaluations.
* `not_accepts_of_A1`: a call in A1 is not accepted by the Rust verifier.
* `not_accepts_of_A3`: a call in A3 is not accepted by the Rust verifier.

## Proof strategy
The judgement `Reads` (`Reads.lean`) has a replay clause: a successful run gives the same result
over any proof that has the same slices at the same positions. The walk `reads_firstHalf`
(`Walk.lean`) therefore says this of the first half. It remains to show that the two proofs have the
same slices.
1. The complete run on `π'` has recorded slices whose widths begin with those of the first half
   (`run_reads`), so the slices of `π'` for the first half exist (`Records.append_inv`).
2. They decode to the first messages of `ms'`, as many as the first half reads. Those are `ms₁`,
   because `ms'` starts with `ms₁` and the two lists have the same kinds, hence the same length
   (`Records.slots`).
3. A slice of a given width is determined by the message it decodes to: decoding, then encoding,
   gives the bytes back. So the slices of `π` and of `π'` are equal (`Records.eq_of_decode`).

The encoder-first law of the codec is not used, and `p ≤ 2^256` is not either: the proof only goes
from bytes to messages and back.

## Assumptions
Hypotheses of the theorems, each explained where it is stated: the dummy queries are off, the point
codec is lawful (`G1CodecLaws`), and for the two consequences `p ≤ 2^256` and calldata shorter than
`2^256` bytes; for A3 also `PointSetsFixed vk F`, a computation on the key.

## Not covered
Event A2: there the Rust verifier accepts (`accepts_of_evalChallengeInDomain`).

## References
docs/SPEC.md §2.3, §2.5; docs/contract-improvements.md A1, A3; Rust:
`proofs/src/transcript/mod.rs:139-175`, `proofs/src/plonk/verifier.rs:238-439`.
-/

set_option autoImplicit false

namespace Midfall.Reference.Schedule

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ### The messages determine the slices -/

/-- A slice of the width of a kind is the encoding of the message it decodes to. For a point this
    is the decoder-first law of the compressed form, for a scalar it holds because only the
    canonical 32 bytes are accepted. -/
theorem msgWire_of_logDispatch {E : VerifierEnv p G₁ G₂ Gₜ} (hc : E.g1.compressedRoundtrip)
    {s : WireSlot} {b : Bytes} {m : Msg (Fr p) G₁} (h : logDispatch E (slotWidth s, b) = some m) :
    msgWire E m = b :=
  msgWire_logDispatch E hc (slotWidth s, b) m (by cases s <;> simp [slotWidth]) h

/-- **Slices for the same kinds that decode to the same messages are equal**, whatever the proofs
    and the positions they were taken from. -/
theorem Records.eq_of_decode {E : VerifierEnv p G₁ G₂ Gₜ} (hc : E.g1.compressedRoundtrip)
    {buf buf' : Bytes} {i i' j j' : Nat} {K : List WireSlot} {r r' : List (Nat × Bytes)}
    (h : Records buf i K r j) (h' : Records buf' i' K r' j') :
    ∀ {ms : List (Msg (Fr p) G₁)}, r.mapM (logDispatch E) = some ms →
      r'.mapM (logDispatch E) = some ms → r = r' := by
  -- Induction on the kinds: the first two slices have the same width and decode to the same
  -- message, so both are its encoding.
  induction h generalizing i' r' with
  | nil => intro ms _ _; cases h'; rfl
  | cons _ _ ih =>
      intro ms hr hr'
      cases h' with
      | cons _ h' =>
          rw [List.mapM_cons] at hr hr'
          obtain ⟨m, hm, hr⟩ := Option.bind_eq_some_iff.mp hr
          obtain ⟨l, hl, hr⟩ := Option.bind_eq_some_iff.mp hr
          cases hr
          obtain ⟨m', hm', hr'⟩ := Option.bind_eq_some_iff.mp hr'
          obtain ⟨l', hl', hr'⟩ := Option.bind_eq_some_iff.mp hr'
          cases hr'
          rw [← msgWire_of_logDispatch hc hm, ← msgWire_of_logDispatch hc hm', ih h' hl hl']

/-! ### The third schedule hypothesis -/

/-- **The first half of the run depends only on the messages it read.**

    In plain words: let the first half of the verifier's run on the proof `π` succeed, with the
    trace `tr` and the evaluations `alg`, after reading the messages `ms₁`. Let `π'` be another
    proof that the verifier reads to the end, as a list of messages that starts with `ms₁`. Then
    the first half of the run on `π'`, for the same public inputs, succeeds with the same `tr` and
    `alg`. This is the hypothesis `PrefixRunDetermined` of `Midfall/Spec/Exclusions.lean`, for the
    port.

    * `hE`: the dummy queries are off, as in `schedRead_schedule`. It is used only to know which
      slices of `π'` were read (`run_reads`).
    * `hc`: accepted 48 bytes of a point are the compressed form of that point (one of the laws of
      `G1CodecLaws`, `compressedRoundtrip`). Otherwise two different byte strings could be read as
      the same point, and the slices of the two proofs could differ. The verifier absorbs the
      value it decoded, not the bytes (`Transcript.read`), so the claim should hold without this
      law; the proof here compares slices and uses it.
    * No condition on the key, none on the hash, and `p ≤ 2^256` is not needed.
    * Not claimed: that the position or the log of the two runs agree. They do; the hypothesis does
      not ask for it.
    * Used by: `not_accepts_of_A1`. -/
theorem prefixRunDetermined_schedule {E : VerifierEnv p G₁ G₂ Gₜ} (hE : E.dummyQueries = false)
    (hc : E.g1.compressedRoundtrip) (H : Hash) (F : Features) (vk : VerifyingKey (Fr p) G₁) :
    PrefixRunDetermined E H F vk := by
  intro inst π π' tr alg t₁ ms₁ ms' h₁ hmap₁ h hpre
  -- (1) the slices of the first half in `π`, and the replay
  obtain ⟨-, recs, hl, hrec, -, hrep⟩ := reads_firstHalf E.g1 F vk inst _ _ _ h₁
  have hlog : t₁.log.toList = recs := by simpa [Transcript.initWithHash] using hl
  rw [hlog] at hmap₁
  -- (2) the slices of `π'` for the same kinds
  obtain ⟨g, t, hrun, -, hmap⟩ := (readMsgs_eq_some_iff E H F vk inst π' ms').mp h
  obtain ⟨-, x, n, -, hrec'⟩ := run_reads hE (H := H) (inst := inst) hrun
  obtain ⟨r₁, r₂, j, hr, hrec₁', -⟩ := hrec'.append_inv
  -- (3) they decode to `ms₁` too: `ms'` starts with it, and both lists have the kinds of the
  -- first half, hence the same length
  rw [hr, List.mapM_append] at hmap
  obtain ⟨a, ha, hmap⟩ := Option.bind_eq_some_iff.mp hmap
  obtain ⟨b, -, hmap⟩ := Option.bind_eq_some_iff.mp hmap
  cases hmap
  obtain ⟨s, hs⟩ := hpre
  have hlen : ms₁.length = a.length := by
    simpa using congrArg List.length ((hrec.slots hmap₁).trans (hrec₁'.slots ha).symm)
  obtain rfl := (List.append_inj hs hlen).1
  -- (4) so they are the same slices and end at the same position; replay the run over `π'`
  obtain rfl := hrec.eq_of_decode hc hrec₁' hmap₁ ha
  obtain rfl := hrec₁'.end_eq.trans hrec.end_eq.symm
  exact ⟨_, hrep π' hrec₁'⟩

/-! ### A1 and A3 without schedule hypotheses -/

/-- **A call in A1 is not accepted by the Rust verifier.**

    In plain words: suppose the verifier, on some proof with the public inputs of the call, reads
    its first messages from the call, and then panics because an input of a lookup has the
    denominator zero. Then no native proof that this call carries is accepted, so excluding these
    calls from the main theorem hides no call that Rust accepts.

    * `hE`: the dummy queries are off, the contract's shape.
    * `hc`: the laws of the point codec; `hp`: a scalar fits in one word; `hbound`: the calldata is
      shorter than `2^256` bytes, true of any real call. They are those of
      `not_accepts_of_lookupZeroDenominator`, whose two schedule hypotheses are proved here.
    * No condition on the key.
    * Not claimed: that the contract rejects the call. It may accept it; this is the difference A1
      is about. -/
theorem not_accepts_of_A1 {E : VerifierEnv p G₁ G₂ Gₜ} (hE : E.dummyQueries = false)
    (hc : G1CodecLaws E.g1) (hp : p ≤ 2 ^ 256) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (cd : Bytes) (hbound : cd.size < 2 ^ 256)
    (hA1 : LookupZeroDenominator (Gₜ := Gₜ) E H F vk ni cd) :
    ¬ Accepts E H F params vk ni acc cd :=
  not_accepts_of_lookupZeroDenominator E H F params vk ni acc cd hc hp hbound
    (readKindsPrefix_schedule hE H F vk)
    (prefixRunDetermined_schedule hE hc.compressedRoundtrip H F vk) hA1

/-- **A call in A3 is not accepted by the Rust verifier.**

    In plain words: suppose the call carries a proof for which Rust's two pairing equations, the
    one of the proof and the one of the accumulator, do not both hold, while the contract's
    combined equation holds. Then Rust accepts no native proof that this call carries.

    * `hF`: `PointSetsFixed vk F`, a computation on the key, for the reason given at
      `schedRead_schedule`: at the challenge `x = 0` the verifier may read fewer scalars. A1 does
      not need it, because its run stops before the opening proof.
    * The other hypotheses are those of `not_accepts_of_A1`.
    * Not claimed: that the contract rejects the call; on A3 its combined equation holds. -/
theorem not_accepts_of_A3 {E : VerifierEnv p G₁ G₂ Gₜ} (hE : E.dummyQueries = false)
    (hc : G1CodecLaws E.g1) (hp : p ≤ 2 ^ 256) (H : Hash) {F : Features}
    (params : ParamsVerifierKZG G₁ G₂) {vk : VerifyingKey (Fr p) G₁} (hF : PointSetsFixed vk F)
    (ni : Nat) (acc : Option AccumulatorEncoding) (cd : Bytes) (hbound : cd.size < 2 ^ 256)
    (hA3 : AccPairingCancels E H F params vk ni acc cd) :
    ¬ Accepts E H F params vk ni acc cd :=
  not_accepts_of_accPairingCancels E H F params vk ni acc cd hc hp hbound
    (readKindsDetermined_schedule hE H hF) hA3

end Midfall.Reference.Schedule
