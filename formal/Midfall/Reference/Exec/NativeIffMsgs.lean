import Midfall.Reference.Exec.TranscriptLog

/-!
# Midfall.Reference.Exec.NativeIffMsgs: the byte-level verifier agrees with the message level

## Purpose
The link from native proof bytes to decoded messages, in the Reference layer (the Rust
verifier as Lean functions; docs/SPEC.md §2.3, §3). The byte-level verifier accepts a proof
exactly when the proof's read log decodes to a message list that the message-level verifier
`verifyMsgs` accepts. `Midfall/Reference/Verdict.lean` imports this file and builds
`verify_iff_msgs` on `verifyShape_iff_msgs_hash`; the Reference verdict of SPEC §2.3 is stated
through it.

The theorems live in the namespace `Midfall.Lowering`, the namespace of the earlier project's
file they were taken from; the namespace is kept so that their names do not change.

## Main definitions
None (theorems only).

## Main statements
* `verifyShape_iff_msgs_hash`: for every transcript hash, running `prepare` on native proof
  bytes, consuming all of them and passing the opening check holds exactly when the run's read
  log decodes to some message list that `verifyMsgs`, with the same hash, accepts.
* `verifyNative_iff_msgs_codec`: the Keccak instance, stated with the port's entry points:
  `verifyNative` accepts exactly when `decodeRust` returns a message list that `verifyMsgs`
  accepts with Keccak.

## Proof strategy
Both sides run one schedule. `verifyMsgs` re-encodes the messages to wire bytes and runs the
same `prepare` (`verifyMsgs_eq_verifyShape`), so the equivalence reduces to one fact: when the
run consumes all of the proof and its log decodes to `ms`, re-encoding `ms` gives the proof back.
That is `logDispatch_recorded` (the decoded messages re-encode to the recorded bytes) chained
with `transcript_log_concat_hash` (the recorded bytes are the consumed prefix). The forward
direction also needs the log to decode at all, which is `presDecoded_prepare`. All of these are
in `Midfall/Reference/Exec/TranscriptLog.lean`. No step looks at the hash. The Keccak theorem
follows because `initFromBytes` is `initWithHash keccak256` (`Transcript.initWithHash_keccak`)
and `decodeRust` is the run-and-decode conjunct (`decodeRust_eq_mapM`, `decodeRust_some`).

## Assumptions
One codec law, as a hypothesis `hc : E.g1.compressedRoundtrip`: decompressing a compressed point
returns the point. Nothing is assumed of the hash. No bound on the field modulus is needed.

## References
docs/SPEC.md §2.3; docs/port-audit.md (review table, `verifyShape_iff_msgs_hash`);
the modelled Rust entry point is `proofs/solidity-verifier/src/test.rs:362-374`.
-/

namespace Midfall.Lowering
open Midfall Midfall.Halo2

-- The section variables: the scalar field and the three groups of the pairing.
variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The codec equivalence on the run, for every hash.**

    In words: run `prepare` (one proof, one public-input column holding `inst`, committed
    instance the identity) on the native proof bytes `π` with a transcript hashing with `H`.
    The composition "the run succeeds, it consumes all of `π`, and the opening check passes"
    (`verifyShape`) holds exactly when the run succeeds, consumes all of `π`, its read log
    decodes record by record (`logDispatch`) to some message list `ms`, and the message-level
    verifier `verifyMsgs` with the same hash `H` accepts `ms`.

    * Hypothesis `hc`: decompressing a compressed point gives the point back. It is what makes
      the decoded messages re-encode to `π` (`logDispatch_recorded`); without it `verifyMsgs`,
      which re-encodes, can run on other bytes than `π`.
    * Does not say: anything about which messages `ms` contains beyond being the log's decode;
      nor that `verifyMsgs` accepts lists that are not the decode of some proof.
    * Used by: `verifyNative_iff_msgs_codec` (its Keccak instance, below) and
      `Midfall.Reference.verify_iff_msgs` (the same in terms of the Reference definitions). -/
theorem verifyShape_iff_msgs_hash (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (π : Bytes) (hc : E.g1.compressedRoundtrip) :
    verifyShape params ((prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
        (Transcript.initWithHash H π)) = .ok () ↔
    ∃ ms, (∃ g t, (prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
          (Transcript.initWithHash H π) = .ok (g, t) ∧ t.pos = t.buffer.size ∧
          t.log.toList.mapM (logDispatch E) = some ms) ∧
      verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok () := by
  -- Strategy: `verifyMsgs` is `verifyShape` on the run from the re-encoded
  -- messages (`verifyMsgs_eq_verifyShape`), so the whole equivalence reduces to: whenever
  -- the run consumes all of `π` and its log decodes to `ms`, re-encoding `ms` gives `π`.
  -- That is `logDispatch_recorded` (the decoded messages re-encode to the recorded bytes,
  -- using `hc` and `presWidths_prepare`) chained with `transcript_log_concat_hash` (the
  -- recorded bytes are the consumed prefix, by `pres_prepare`). The forward direction also
  -- needs the log to decode at all, which is `presDecoded_prepare`. No step looks at `H`.
  set sched : TranscriptM (DualMSM (Fr p) G₁ G₂ Gₜ)
      := prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]
  have hpres : Pres sched := pres_prepare (p := p) E F vk [[1]] [[inst.toList]]
  have hwid : PresWidths sched := presWidths_prepare (p := p) E F vk [[1]] [[inst.toList]]
  have hdcd : PresDecoded E sched := presDecoded_prepare (p := p) E F vk [[1]] [[inst.toList]]
  -- The re-encoding of a log decode of a run that consumed all of `π` is `π`.
  have hfold_of : ∀ (g : DualMSM (Fr p) G₁ G₂ Gₜ) (t : Transcript) (ms : List (Msg (Fr p) G₁)),
      sched.run (Transcript.initWithHash H π) = .ok (g, t) → t.pos = t.buffer.size →
      t.log.toList.mapM (logDispatch E) = some ms →
      ms.foldl (init := Bytes.empty) (fun acc m => ByteArray.append acc (msgWire E m)) = π := by
    intro g t ms hrun hpos hmap
    have hw : Transcript.LogWidths t :=
      hwid (Transcript.initWithHash H π) t g (Transcript.LogWidths.initWithHash H π) hrun
    have hrec : t.recorded = π.extract 0 t.pos := transcript_log_concat_hash hpres H π hrun
    have hbuf : t.buffer = π := Pres.buffer hpres (Transcript.tiled_initWithHash H π) hrun
    rw [logDispatch_recorded (p := p) E hc t hw ms hmap, hrec]
    exact extract_whole π t.pos (by rw [hpos, hbuf])
  constructor
  · intro hshape
    obtain ⟨g, t, hrun, hempty, _hcheck⟩ := verifyShape_ok hshape
    have hpos : t.pos = t.buffer.size := ((assertEmpty_ok_iff t).mp hempty).symm
    have hd : Transcript.LogDecoded E t :=
      hdcd (Transcript.initWithHash H π) t g (Transcript.LogDecoded.initWithHash E H π) hrun
    obtain ⟨ms, hmap⟩ := logDecoded_mapM_some E t hd
    refine ⟨ms, ⟨g, t, hrun, hpos, hmap⟩, ?_⟩
    rw [verifyMsgs_eq_verifyShape (p := p) E H F params vk inst ms,
      hfold_of g t ms hrun hpos hmap]
    exact hshape
  · rintro ⟨ms, ⟨g, t, hrun, hpos, hmap⟩, hvm⟩
    rw [verifyMsgs_eq_verifyShape (p := p) E H F params vk inst ms,
      hfold_of g t ms hrun hpos hmap] at hvm
    exact hvm

/-- **The byte-level verifier agrees with the message level, with Keccak.**

    In words: `verifyNative` accepts the native proof `π` for the public inputs `inst` exactly
    when `decodeRust` decodes `π` to some message list `ms` and `verifyMsgs` with Keccak
    accepts `ms`.

    * Hypothesis `hc`: decompressing a compressed point gives the point back, as for
      `verifyShape_iff_msgs_hash`. It is the only codec law needed.
    * Does not say: anything for a hash other than Keccak (that is
      `verifyShape_iff_msgs_hash`), nor anything about message lists that are not the decode
      of a proof.
    * Used by: no proof at present; `Midfall/Reference/Verdict.lean` names it as an instance of
      its hash-generic `verify_iff_msgs`. -/
theorem verifyNative_iff_msgs_codec (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes) (hc : E.g1.compressedRoundtrip) :
    verifyNative (Gₜ := Gₜ) E F params vk inst π = .ok () ↔
    ∃ ms, decodeRust (Gₜ := Gₜ) E F vk inst π = some ms ∧
      verifyMsgs (Gₜ := Gₜ) E keccak256 F params vk inst ms = .ok () := by
  -- The Keccak instance of `verifyShape_iff_msgs_hash`: `verifyNative` is `verifyShape` on the
  -- run from `initFromBytes π`, which is `initWithHash keccak256 π` by `rfl`, and
  -- `decodeRust π = some ms` is the run-and-log-decode conjunct (`decodeRust_some` one way,
  -- `decodeRust_eq_mapM` the other).
  rw [verifyNative_eq_verifyShape (p := p) E F params vk inst π,
    ← Transcript.initWithHash_keccak, verifyShape_iff_msgs_hash (p := p) E keccak256 F params
      vk inst π hc]
  refine exists_congr fun ms => and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨g, t, hrun, hpos, hmap⟩
    rw [decodeRust_eq_mapM (p := p) E F vk inst π g t hrun hpos]
    exact hmap
  · exact decodeRust_some (p := p) E F vk inst π ms

end Midfall.Lowering
