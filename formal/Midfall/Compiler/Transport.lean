import Midfall.LoweringV3.EndToEnd
import Midfall.LoweringV3.TranscriptRows

/-!
Factor the native proof transport away from Yul. For fixed calldata produced by the
real encoder, the reference and the strict ABI predicate agree even on rejection.
What remains for all inputs is coverage of accepted proofs by the wire decoder.
No successful encoding, verifier result or schedule is assumed in the equivalence
between those two *properties*. The proof uses the existing codec and layout lemmas.
Conversely, every strict raw acceptance has a native preimage independently of
coverage, provided that encoding a point to compressed form can be decoded.
-/

set_option autoImplicit false

namespace Midfall.CheckedGenerator

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.LoweringV3

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

variable (R : Render p G₁ G₂ Gₜ)

/-- These are the only shape facts we need from *either* quotient mode.
    No projection mentions the VM program, the Direct section or memory addresses. -/
structure WireFacts : Prop where
  fieldBound : p < 2 ^ 256
  start : R.plan.proofLayout.proofCptr = abiVerifyProofProofCptr
  width : R.plan.proofLayout.proofLen =
    (RepackedProofLayoutPlan.fromProofLayout R.plan.proofLayout).repackedLen
  finish : R.plan.proofLayout.proofEnd =
    R.plan.proofLayout.proofCptr + R.plan.proofLayout.proofLen
  total : R.plan.proofLayout.proofEnd + 32 + 32 * R.cfg.numInstances < 2 ^ 256

theorem wireFacts_of_validV3 (hv : ValidV3 R) : WireFacts R := by
  have hf := pfxFacts_of_validV3 hv
  refine ⟨?_, hf.lCptr, proofLen_eq_repackedLen_of_validV3 R hv, hf.lEnd, hf.cdBound⟩
  rw [hv.env.modulus]
  norm_num [frModulusConstant]

/-- Sufficient conditions for sharing a call interface even with distinct VK
    payloads and generated code. Prove these equalities from the two planners. -/
structure SameInterface (S : Render p G₁ G₂ Gₜ) : Prop where
  env : R.E = S.E
  params : R.params = S.params
  key : R.vk = S.vk
  count : R.cfg.numInstances = S.cfg.numInstances
  layout : R.plan.proofLayout = S.plan.proofLayout

theorem same_calls {S : Render p G₁ G₂ Gₜ} (h : SameInterface R S) :
    (∀ π u, calldataOfV3 R π u = calldataOfV3 S π u) ∧
    (∀ cd, LeanAccepts R keccak256 cd ↔ LeanAccepts S keccak256 cd) := by
  constructor
  · intro π u
    unfold calldataOfV3
    rw [h.env, h.count, h.layout]
  · intro cd
    unfold Midfall.LoweringV2.LeanAccepts
    rw [h.env, h.params, h.key, h.count, h.layout]

abbrev nativeOK (π : Bytes) (u : Array (Fr p)) : Prop :=
  verifyNative (Gₜ := Gₜ) R.E Features.solidity R.params R.vk u π = .ok ()

def Transport : Prop :=
  ∀ π u, u.size = R.cfg.numInstances →
    (nativeOK R π u ↔ ∃ cd, calldataOfV3 R π u = .ok cd ∧ LeanAccepts R keccak256 cd)

/-- A proof-dependent property to prove, not an input restriction for the compiler. -/
def AcceptedWire : Prop :=
  ∀ π u, u.size = R.cfg.numInstances → nativeOK R π u →
    ∃ ms, decodeWire (p := p) (RepackedProofLayoutPlan.fromProofLayout R.plan.proofLayout)
      R.E.g1 π = some ms

/-- Characterize exactly what the live encoder emits. -/
theorem encoded_iff_wire {π cd : Bytes} {u : Array (Fr p)} (hn : u.size = R.cfg.numInstances) :
    calldataOfV3 R π u = .ok cd ↔
      ∃ ms, decodeWire (p := p) (RepackedProofLayoutPlan.fromProofLayout R.plan.proofLayout)
        R.E.g1 π = some ms ∧
        cd = Midfall.Lowering.calldataOf (p := p) R.E.g1 ms (u.toList.map frWord) := by
  let plan := RepackedProofLayoutPlan.fromProofLayout R.plan.proofLayout
  unfold calldataOfV3 Midfall.Lowering.repackThenEncode
  constructor
  · intro h
    obtain ⟨proof, hm, he⟩ := Midfall.Lowering.except_bind_ok _ _ h
    obtain ⟨ms, hw, rfl⟩ :=
      (repack_spec_wire (p := p) plan R.E.g1 π proof).mp (except_mapError_ok hm)
    rw [ite_eq_right (not_not_intro hn)] at he
    exact ⟨ms, hw, (Except.ok.inj he).symm⟩
  · rintro ⟨ms, hw, rfl⟩
    have hr := (repack_spec_wire (p := p) plan R.E.g1 π
      (encodeContractProof (p := p) R.E.g1 ms)).mpr ⟨ms, hw, rfl⟩
    unfold plan at hr
    rw [hr]
    simp only [Except.mapError]
    simp [hn]
    rfl

/-- An encoding determines the messages, the original instances and the
exact canonical words. No final pairing check is needed here. -/
theorem decode_of_encoding (hf : WireFacts R) (hc : G1CodecLaws R.E.g1)
    {π cd : Bytes} {u : Array (Fr p)} (hn : u.size = R.cfg.numInstances)
    (he : calldataOfV3 R π u = .ok cd) :
    ∃ ms, decodeWire (p := p) (RepackedProofLayoutPlan.fromProofLayout R.plan.proofLayout)
      R.E.g1 π = some ms ∧
      decodeCalldata (p := p) R.plan.proofLayout R.cfg.numInstances R.E.g1 cd =
        some (ms, (u.toList.map frWord).toArray) ∧
      Midfall.LoweringV2.instOfWords? (p := p) (u.toList.map frWord).toArray = some u := by
  obtain ⟨ms, hw, hcd⟩ := (encoded_iff_wire R hn).mp he
  have hp := hf.fieldBound
  let ws := u.toList.map frWord
  have hlt : ∀ w ∈ ws, w.toNat < p := by
    intro w h
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    exact frWord_toNat_lt hp x
  have hinst : Midfall.LoweringV2.instOfWords? (p := p) ws.toArray = some u := by
    simpa [ws] using instOfWords?_map_frWord hp u.toList
  have hd : decodeCalldata (p := p) R.plan.proofLayout R.cfg.numInstances R.E.g1 cd =
      some (ms, ws.toArray) := by
    rw [hcd]
    exact calldata_roundtrip (p := p) (le_of_lt hp) R.plan.proofLayout hf.start
      hf.width hf.finish R.E.g1 hc ms (decodeWire_slots _ _ _ hw)
      R.cfg.numInstances ws (by simp [ws, hn]) hlt hf.total
  exact ⟨ms,hw,hd,hinst⟩

/-- This theorem does not require LoweringEquivalenceV3, the query map, a challenge
    restriction, or a deployment. Re-serializing messages recovers the original π. -/
theorem native_iff_leanAccepts_of_encoded (hf : WireFacts R) (hc : G1CodecLaws R.E.g1)
    {π cd : Bytes} {u : Array (Fr p)} (hn : u.size = R.cfg.numInstances)
    (he : calldataOfV3 R π u = .ok cd) :
    nativeOK R π u ↔ LeanAccepts R keccak256 cd := by
  obtain ⟨ms,hw,hd,hinst⟩ := decode_of_encoding R hf hc hn he
  let ws := u.toList.map frWord
  have same : nativeOK R π u ↔
      verifyMsgs (Gₜ := Gₜ) R.E keccak256 Features.solidity R.params R.vk u ms = .ok () := by
    have hbytes := decodeWire_wire R.E hc.compressedRoundtrip _ π hw
    unfold nativeOK
    rw [verifyNative_eq_verifyShape, verifyMsgs_eq_verifyShape, hbytes,
      ← Transcript.initWithHash_keccak]
    exact Iff.rfl
  constructor
  · exact fun ok => ⟨ms, ws.toArray, u, hd, hinst, same.mp ok⟩
  · rintro ⟨ms', ws', u', hd', hi', ok⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hd'.symm.trans hd))
    cases Option.some.inj (hi'.symm.trans hinst)
    exact same.mpr ok

/-- Necessary and sufficient remaining obligation for the native interface. -/
theorem transport_iff_acceptedWire (hf : WireFacts R) (hc : G1CodecLaws R.E.g1) :
    Transport R ↔ AcceptedWire R := by
  constructor
  · intro tr π u hn ok
    obtain ⟨cd, he, _⟩ := (tr π u hn).mp ok
    obtain ⟨ms, hw, _⟩ := (encoded_iff_wire R hn).mp he
    exact ⟨ms, hw⟩
  · intro cover π u hn
    constructor
    · intro ok
      obtain ⟨ms, hw⟩ := cover π u hn ok
      have he := (encoded_iff_wire R (π := π)
        (cd := Midfall.Lowering.calldataOf (p := p) R.E.g1 ms (u.toList.map frWord)) hn).mpr
        ⟨ms, hw, rfl⟩
      exact ⟨_, he, (native_iff_leanAccepts_of_encoded R hf hc hn he).mp ok⟩
    · rintro ⟨cd, he, ha⟩
      exact (native_iff_leanAccepts_of_encoded R hf hc hn he).mpr ha

/-- One sufficient route uses slot agreement only for accepted proofs of the right
    arity. The unrestricted PrepareLogSlots implies this premise. -/
theorem acceptedWire_of_schedule (hc : R.E.g1.compressedRoundtrip)
    (schedule : ∀ π u, u.size = R.cfg.numInstances → nativeOK R π u →
      ∀ ms, decodeRust (Gₜ := Gₜ) R.E Features.solidity R.vk u π = some ms →
        ms.map Msg.slot =
          (RepackedProofLayoutPlan.fromProofLayout R.plan.proofLayout).slots) :
    AcceptedWire R := by
  intro π u hn ok
  obtain ⟨ms, hd, _⟩ := (verifyNative_iff_msgs_codec (p := p) R.E Features.solidity
    R.params R.vk u π hc).mp ok
  let plan := RepackedProofLayoutPlan.fromProofLayout R.plan.proofLayout
  have hr := repack_spec_of_decodeRust (p := p) R.E Features.solidity R.vk u π plan
    hc (schedule π u hn ok) ms hd
  obtain ⟨ms', hw, _⟩ := (repack_spec_wire (p := p) plan R.E.g1 π _).mp hr
  exact ⟨ms', hw⟩

private theorem words_of_inst {ws : Array Word256} {u : Array (Fr p)}
    (hp : p < 2 ^ 256) (hi : Midfall.LoweringV2.instOfWords? ws = some u) :
    u.toList.map frWord = ws.toList := by
  have aux : ∀ (l : List Word256) (xs : List (Fr p)),
      l.mapM Midfall.LoweringV2.frOfWord? = some xs → xs.map frWord = l := by
    intro l
    induction l with
    | nil => intro xs h; cases h; rfl
    | cons w l ih =>
      intro xs h
      obtain ⟨x, ys, hw, hy, rfl⟩ := mapM_cons_parts h
      rw [List.map_cons, ih ys hy]
      unfold Midfall.LoweringV2.frOfWord? at hw
      split at hw
      · next hlt =>
          cases Option.some.inj hw
          have eq : frWord (p := p) (Nat.cast w.toNat) = w := by
            apply BitVec.eq_of_toNat_eq
            rw [frWord_toNat hp, ZMod.val_natCast_of_lt hlt]
          rw [eq]
      · cases hw
  unfold Midfall.LoweringV2.instOfWords? at hi
  obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp hi
  simpa using aux ws.toList xs hx

private theorem wire_of_messages (hp : p < 2 ^ 256)
    (hc : Midfall.LoweringV3.G1CodecLawsV3 R.E.g1) (ms : List (Msg (Fr p) G₁))
    (hs : ms.map Msg.slot =
      (RepackedProofLayoutPlan.fromProofLayout R.plan.proofLayout).slots) :
    ∃ π, decodeWire (p := p) (RepackedProofLayoutPlan.fromProofLayout R.plan.proofLayout)
      R.E.g1 π = some ms := by
  let record := fun m : Msg (Fr p) G₁ => (slotWidth (Msg.slot m), msgWire R.E m)
  have read : ∀ m, logDispatch R.E (record m) = some m := by
    intro m
    cases m <;>
      simp [logDispatch, record, Msg.slot, msgWire, slotWidth, hashableG1_width,
        hashableFr_width, g1CompressedWidth, frOfRepr_frToRepr hp.le, hc.compressedEncoderFirst]
  have allRead : ∀ xs : List (Msg (Fr p) G₁), (xs.map record).mapM (logDispatch R.E) = some xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons m xs ih =>
      rw [List.map_cons, List.mapM_cons, read, ih]
      rfl
  let π := (ms.map record).foldl (fun (acc : Bytes) r => acc ++ r.2) Bytes.empty
  refine ⟨π, decodeWire_of_logSized R.E _ π (ms.map record) ms (allRead ms) ?_ rfl hs⟩
  intro r hr
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hr
  cases m with
  | fr s => exact frToRepr_size s
  | g1 q => exact hc.compressedWidth q

/-- A canonical raw decode has a compressed preimage, independently
of both the prepared opening and the selection of the final check. -/
theorem encoding_of_decode (hf : WireFacts R)
    (hc : Midfall.LoweringV3.G1CodecLawsV3 R.E.g1)
    {cd : Bytes} {ms : List (Msg (Fr p) G₁)} {ws : Array Word256} {u : Array (Fr p)}
    (hd : decodeCalldata (p := p) R.plan.proofLayout R.cfg.numInstances R.E.g1 cd = some (ms,ws))
    (hi : Midfall.LoweringV2.instOfWords? (p := p) ws = some u) :
    u.size = R.cfg.numInstances ∧ ∃ π, calldataOfV3 R π u = .ok cd := by
  have hs := TranscriptRows.decodeCalldata_slots (R := R) (ms := ms) (cd := cd)
    (instW := ws) (inst := u) ⟨hd, hi⟩
  obtain ⟨π, hw⟩ := wire_of_messages R hf.fieldBound hc ms hs
  have hn : u.size = R.cfg.numInstances := by
    rw [TranscriptRows.instOfWords?_size hi]
    obtain ⟨_, _, _, _, _, _, _, _, _, hws⟩ :=
      decodeCalldata_facts _ _ _ _ _ _ hd
    simp [hws]
  have he : calldataOfV3 R π u = .ok cd := by
    apply (encoded_iff_wire R hn).mpr
    refine ⟨ms, hw, ?_⟩
    rw [words_of_inst hf.fieldBound hi]
    exact calldata_canonical _ _ _ hc.eipRoundtrip _ _ _ hd
  exact ⟨hn,π,he⟩

/-- No producer provenance is needed. A strict raw acceptance supplies an
    accepted native proof and instances whose encoding is exactly the caller's
    bytes. This direction needs no schedule or accepted-wire hypothesis. -/
theorem raw_iff_exists_native (hf : WireFacts R)
    (hc : Midfall.LoweringV3.G1CodecLawsV3 R.E.g1) (cd : Bytes) :
    LeanAccepts R keccak256 cd ↔ ∃ π u, u.size = R.cfg.numInstances ∧
      calldataOfV3 R π u = .ok cd ∧ nativeOK R π u := by
  constructor
  · intro ha
    have ⟨ms, ws, u, hd, hi, _⟩ := ha
    obtain ⟨hn,π,he⟩ := encoding_of_decode R hf hc hd hi
    exact ⟨π, u, hn, he,
      (native_iff_leanAccepts_of_encoded R hf hc.toG1CodecLaws hn he).mpr ha⟩
  · rintro ⟨π, u, hn, he, ok⟩
    exact (native_iff_leanAccepts_of_encoded R hf hc.toG1CodecLaws hn he).mp ok

#assert_axioms decode_of_encoding [propext, Classical.choice, Quot.sound] native []
#assert_axioms encoding_of_decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms raw_iff_exists_native [propext, Classical.choice, Quot.sound] native []
#assert_axioms wireFacts_of_validV3 [propext, Classical.choice, Quot.sound] native []
#assert_axioms same_calls [propext, Classical.choice, Quot.sound] native []
#assert_axioms encoded_iff_wire [propext, Classical.choice, Quot.sound] native []
#assert_axioms native_iff_leanAccepts_of_encoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms transport_iff_acceptedWire [propext, Classical.choice, Quot.sound] native []
#assert_axioms acceptedWire_of_schedule [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator
