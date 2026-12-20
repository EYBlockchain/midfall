import Midfall.Compiler.Decider.Native

/-! Both quantifier orders for compressed and ABI proofs in all placements. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.LoweringV3 Midfall.LoweringW Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {R : Render r G₁ G₂ Gₜ}
  {π cd : Bytes} {u : Array (Fr r)} {d : DualMSM (Fr r) G₁ G₂ Gₜ}


abbrev Enc (gi : GenInput r G₁ G₂ Gₜ) (out : CertOut) :=
  calldataOfV3 (renderOf gi out)

abbrev Raw (gi : GenInput r G₁ G₂ Gₜ) (out : CertOut) :=
  LeanAcceptsAcc (renderOf gi out) keccak256

theorem wire (h : NativeSchedule.check gi.vk out.out.plan.proofLayout = true)
    (hwf : gi.vk.WellFormed Features.solidity) (hc : gi.E.g1.compressedRoundtrip)
    (hr : prepareProof gi π u = .ok d) :
    ∃ ms, decodeWire (p := r) (RepackedProofLayoutPlan.fromProofLayout out.out.plan.proofLayout)
      gi.E.g1 π = some ms := by
  let R := renderOf gi out
  obtain ⟨ms,hd⟩ := prepared_decode hr
  let plan := RepackedProofLayoutPlan.fromProofLayout out.out.plan.proofLayout
  have slots := readScheduleAgrees_of_prepareLogSlots R
    (NativeSchedule.prepare_log_slots R h hwf) u π
  have repack := repack_spec_of_decodeRust (p := r) gi.E Features.solidity gi.vk u π plan
    hc slots ms hd
  obtain ⟨ms',hw,_⟩ := (repack_spec_wire (p := r) plan gi.E.g1 π _).mp repack
  exact ⟨ms',hw⟩

theorem prepare_messages (hc : gi.E.g1.compressedRoundtrip)
    {plan : RepackedProofLayoutPlan} {ms : List (Msg (Fr r) G₁)}
    (hw : decodeWire (p := r) plan gi.E.g1 π = some ms) :
    prepareProof gi π u = prepareMsgs (Gₜ := Gₜ) gi.E keccak256 Features.solidity gi.vk u ms := by
  unfold prepareProof prepareMsgs
  rw [decodeWire_wire gi.E hc _ π hw]
  rfl

theorem encoded (hf : WireFacts (renderOf gi out)) (hc : G1CodecLaws gi.E.g1)
    (hn : u.size = gi.cfg.numInstances) (he : Enc gi out π u = .ok cd) :
    Native gi π u ↔ Raw gi out cd := by
  obtain ⟨ms,hw,hd,hi⟩ := decode_of_encoding (renderOf gi out) hf hc hn he
  have w : (u.toList.map frWord).toArray = u.map frWord := by
    apply Array.toList_inj.mp
    simp
  rw [w] at hd hi
  rw [verify_ok,prepare_messages (gi := gi) hc.compressedRoundtrip hw]
  constructor
  · rintro ⟨d,hp,hf⟩
    exact ⟨ms,u.map frWord,u,hd,hi,d,hp,(agrees gi out _ d).symm.trans hf⟩
  · rintro ⟨ms',ws',u',hd',hi',d,hp,hf⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hd'.symm.trans hd))
    cases Option.some.inj (hi'.symm.trans hi)
    exact ⟨d,hp,(agrees gi out _ d).trans hf⟩

/-- A successful batch has an encoding even when neither separate
pairing equation is available. -/
theorem transport (hf : WireFacts (renderOf gi out)) (hc : G1CodecLaws gi.E.g1)
    (h : NativeSchedule.check gi.vk out.out.plan.proofLayout = true)
    (hwf : gi.vk.WellFormed Features.solidity) (hn : u.size = gi.cfg.numInstances) :
    Native gi π u ↔ ∃ cd, Enc gi out π u = .ok cd ∧ Raw gi out cd := by
  constructor
  · intro ok
    obtain ⟨d,hd,_⟩ := verify_ok.mp ok
    obtain ⟨ms,hw⟩ := wire h hwf hc.compressedRoundtrip hd
    have he := (encoded_iff_wire (renderOf gi out) (π := π) (u := u)
      (cd := Midfall.Lowering.calldataOf (p := r) gi.E.g1 ms (u.toList.map frWord)) hn).mpr
      ⟨ms,hw,rfl⟩
    exact ⟨_,he,(encoded hf hc hn he).mp ok⟩
  · rintro ⟨cd,he,ok⟩
    exact (encoded hf hc hn he).mpr ok

/-- Strict raw acceptance characterizes precisely the image of accepted
native proofs. The bytes need not have come from an honest encoder. -/
theorem preimage (hf : WireFacts (renderOf gi out)) (hc : LoweringV3.G1CodecLawsV3 gi.E.g1) :
    Raw gi out cd ↔ ∃ π u, u.size = gi.cfg.numInstances ∧
      Enc gi out π u = .ok cd ∧ Native gi π u := by
  constructor
  · intro ok
    have ⟨ms,ws,inst,hd,hi,_⟩ := ok
    obtain ⟨hn,p,he⟩ := encoding_of_decode _ hf hc hd hi
    exact ⟨p,inst,hn,he,(encoded hf hc.toG1CodecLaws hn he).mpr ok⟩
  · rintro ⟨p,inst,hn,he,ok⟩
    exact (encoded hf hc.toG1CodecLaws hn he).mp ok


#assert_axioms wire [propext, Classical.choice, Quot.sound] native []
#assert_axioms prepare_messages [propext, Classical.choice, Quot.sound] native []
#assert_axioms encoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms transport [propext, Classical.choice, Quot.sound] native []
#assert_axioms preimage [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
