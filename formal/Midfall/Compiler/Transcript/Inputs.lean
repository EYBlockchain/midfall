import Midfall.Compiler.Transcript.Fields
import Midfall.Compiler.Weights.Interval

/-! Physical calldata inputs of the parser. Each point is identified
by all 128 bytes. Every scalar uses its canonical field word. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parser

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3 Midfall.LoweringV3.TranscriptRows
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Midfall.CheckedGenerator.Solidity

open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
  {b : Bundle} {cd : Bytes} {ms : List (Msg FrR G₁)} {iw : Array Word256} {inst : Array FrR}

variable {E : VerifierEnv r G₁ G₂ Gₜ} {vk : VerifyingKey FrR G₁}
  {t u v : Transcript} {tr : VerifierTrace FrR G₁}


variable {G : Type} {codec : G1Codec G} {xs ys : List (Event G)}

open NativeSchedule (permCount evalCount)
variable {x : SnapXcript r G₁} {t₁ t₂ t₃ : Transcript}

open Midfall.Yul (PairingProduct)
open Midfall.LoweringV3.VkWindow (wordFrom_cdWord)
variable {c₂ : G2Enc G₂} {product : PairingProduct} {p q : Nat} {slots : List WireSlot}


theorem words_of_fields {ws : List Word256} {xs : List FrR}
    (h : ws.mapM (LoweringV2.frOfWord? (p := r)) = some xs) :
    ws = xs.map frWord := by
  induction ws generalizing xs with
  | nil =>
    rw [List.mapM_nil] at h
    cases h
    rfl
  | cons w ws ih =>
    rw [List.mapM_cons] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hy, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [LoweringV2.frOfWord?] at hx
    split at hx
    · rename_i hw
      cases hx
      rw [List.map_cons, LagrangeRows.frWord_ofNat_toNat (p := r) (by decide) hw, ih hy]
    · cases hx

theorem inst_words (hd : Decoded R cd ms iw inst) :
    (instanceOffsets (R.plan.proofLayout.proofEnd + 32) R.cfg.numInstances).map (cdWord cd) =
      inst.toList.map frWord := by
  obtain ⟨hd,hw⟩ := hd
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := decodeCalldata_facts _ _ _ _ _ _ hd
  obtain ⟨xs,hs,he⟩ := Option.map_eq_some_iff.mp hw
  cases he
  rw [instanceOffsets, List.map_map, List.toList_toArray]
  exact words_of_fields hs

theorem fields_of_decode (hd : Decoded R cd ms iw inst) :
    FieldWords cd (checks R.plan.proofLayout R.cfg.numInstances) := by
  have hs := (decodeCalldata_facts _ _ _ _ _ _ hd.1).2.2.2.2.2.2.2.2.1
  refine field_append.mpr ⟨?_, decoded_checks hs⟩
  intro i hi
  have hmem := List.mem_map_of_mem (f := cdWord cd) hi
  rw [inst_words hd] at hmem
  obtain ⟨z,_,he⟩ := List.mem_map.mp hmem
  rw [← he, frWord_toNat (by decide : r < 2^256)]
  exact z.val_lt

theorem fields_iff (h : WireFacts R) (he : Eligible R cd)
    (holds : Eip2537.Holds (P := P) R.E.g1 c₂ product) (hc : G1CodecLaws R.E.g1) :
    FieldWords cd (checks R.plan.proofLayout R.cfg.numInstances) ↔
      ∃ ms iw inst, Decoded R cd ms iw inst :=
  ⟨fields_decode h he holds hc, by rintro ⟨_,_,_,hd⟩; exact fields_of_decode hd⟩

theorem inst_read (hd : Decoded R cd ms iw inst) {s : EvmState}
    (hcd : s.env.calldata = cd.data.toList) :
    Weights.Instances s (R.plan.proofLayout.proofEnd+32) inst.toList := by
  intro i x hi
  have e := congrArg (fun a : List Word256 => a[i]?) (inst_words hd)
  have hi' : i < R.cfg.numInstances := by
    have := List.getElem?_eq_some_iff.mp hi
    rw [← decoded_inst_size hd]
    simpa using this.choose
  simp [instanceOffsets, hi, hi'] at e
  rw [hcd, wordFrom_cdWord]
  exact e

inductive Laid (c : G1Codec G) (bytes : Bytes) : Nat → List (Event G) → Nat → Prop
  | nil (i : Nat) : Laid c bytes i [] i
  | point {i j : Nat} {z : G} {es : List (Event G)}
      (raw : bytesTake bytes i 128 = some (c.toEip z)) (rest : Laid c bytes (i+128) es j) :
      Laid c bytes i (.point z :: es) j
  | scalar {i j : Nat} {z : FrR} {es : List (Event G)}
      (raw : cdWord bytes i = frWord z) (rest : Laid c bytes (i+32) es j) :
      Laid c bytes i (.scalar z :: es) j
  | squeeze {i j : Nat} {z : FrR} {es : List (Event G)} (rest : Laid c bytes i es j) :
      Laid c bytes i (.squeeze z :: es) j

theorem laid_of_decode {es : List (Event G₁)} {codec : G1Codec G₁}
    (hc : codec.eipRoundtrip)
    (h : decodeSlots (p := r) codec cd (tags es) p = some (es.filterMap Event.wire,q)) :
    Laid codec cd p es q := by
  induction es generalizing p with
  | nil =>
    change some ([],p) = some (([] : List (Msg FrR G₁)),q) at h
    cases h
    exact .nil _
  | cons e es ih =>
    cases e with
    | squeeze => exact .squeeze (ih h)
    | point z =>
      obtain ⟨b,Q,ms,q',_,hb,hq,hrest,he,hq'⟩ :=
        decodeSlots_g1_inv (tags es) p (Msg.g1 z :: es.filterMap Event.wire) q h
      cases he
      cases hq'
      rw [← hc _ _ hq] at hb
      exact .point hb (ih hrest)
    | scalar z =>
      obtain ⟨ms,q',hw,ht,he,hq⟩ :=
        decodeSlots_fr_inv (tags es) p (Msg.fr z :: es.filterMap Event.wire) q h
      cases he
      cases hq
      exact .scalar (LagrangeRows.frWord_ofNat_toNat (p := r) (by decide) hw).symm (ih ht)

theorem Witness.laid (h : Witness R cd ms iw inst x) (hc : R.E.g1.eipRoundtrip) :
    Laid R.E.g1 cd R.plan.proofLayout.proofCptr (events R.vk x) R.plan.proofLayout.proofEnd := by
  apply laid_of_decode hc
  rw [tags, h.wire, decodeCalldata_slots h.decoded]
  exact (decodeCalldata_facts _ _ _ _ _ _ h.decoded.1).2.2.2.2.2.2.2.2.1

#assert_axioms fields_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms inst_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Witness.laid [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
