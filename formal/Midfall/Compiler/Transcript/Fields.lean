import Midfall.Compiler.Transcript.Recover
import Midfall.LoweringV3.PcsRows

/-! Reduce strict decoding on a preflighted call to checking the field
words. Every calldata proof position has precisely one owner. -/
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


def scalarOffsets : List WireSlot → Nat → List Nat
  | [], _ => []
  | .g1 :: ss, p => scalarOffsets ss (p+128)
  | .fr :: ss, p => p :: scalarOffsets ss (p+32)

def instanceOffsets (base n : Nat) : List Nat :=
  (List.range n).map (fun i => base + 32*i)

def checks (l : ProofCalldataLayout) (n : Nat) :=
  instanceOffsets (l.proofEnd + 32) n ++
    scalarOffsets (RepackedProofLayoutPlan.fromProofLayout l).slots l.proofCptr

def FieldWords (cd : Bytes) (ps : List Nat) : Prop :=
  ∀ p ∈ ps, (cdWord cd p).toNat < r

instance (cd : Bytes) (ps : List Nat) : Decidable (FieldWords cd ps) := by
  unfold FieldWords
  infer_instance

theorem field_append {ps qs : List Nat} : FieldWords cd (ps ++ qs) ↔
    FieldWords cd ps ∧ FieldWords cd qs := List.forall_mem_append

theorem field_cons {ps : List Nat} : FieldWords cd (p :: ps) ↔
    (cdWord cd p).toNat < r ∧ FieldWords cd ps := List.forall_mem_cons

theorem good_word (holds : Eip2537.Holds (P := P) R.E.g1 c₂ product)
    (hc : G1CodecLaws R.E.g1) (hv : PointCheck.ValidAt cd p) :
    g1WordsOk cd p = true ∧ ∃ b Q, bytesTake cd p 128 = some b ∧
      R.E.g1.ofEip? b = some Q ∧ R.E.g1.toEip Q = b := by
  obtain ⟨b,hb,hv⟩ := hv
  obtain ⟨Q,hq,eq⟩ := (PointCheck.valid_iff_decode holds (bytesTake_size hb)).mp hv
  subst b
  have he : bytesTake (R.E.g1.toEip Q) 0 128 = some (R.E.g1.toEip Q) := by
    rw [← bytesTake_size hb, TranscriptRows.bytesTake_whole]
  exact ⟨(g1WordsOk_eq_of_take_some hb he).trans (g1WordsOk_toEip R.E.g1 hc Q),
    _, Q, hb, hq, rfl⟩

theorem decode_from_checks (holds : Eip2537.Holds (P := P) R.E.g1 c₂ product)
    (hc : G1CodecLaws R.E.g1) (points : PointCheck.All cd (PointCheck.slotOffsets slots p))
    (fields : FieldWords cd (scalarOffsets slots p)) :
    ∃ ms, decodeSlots (p := r) R.E.g1 cd slots p = some (ms, p + eipWidthSum slots) := by
  induction slots generalizing p with
  | nil => exact ⟨[],rfl⟩
  | cons a slots ih =>
    cases a with
    | g1 =>
      obtain ⟨h₁,h₂⟩ := (PointCheck.all_cons _ _ _).mp points
      obtain ⟨hok,b,Q,hb,hq,_⟩ := good_word (R := R) holds hc h₁
      obtain ⟨ms,hm⟩ := ih h₂ fields
      refine ⟨Msg.g1 Q :: ms, ?_⟩
      rw [decodeSlots, eipWidthSum_cons, ← Nat.add_assoc]
      simp [g1EipWidth, slotEipWidth, hok, guard, hb, hq, hm]
    | fr =>
      obtain ⟨h₁,h₂⟩ := field_cons.mp fields
      obtain ⟨ms,hm⟩ := ih (p := p+32) points h₂
      refine ⟨Msg.fr (Nat.cast (cdWord cd p).toNat) :: ms, ?_⟩
      rw [decodeSlots, eipWidthSum_cons, ← Nat.add_assoc]
      simp only [slotEipWidth, h₁, guard, ite_true, hm]
      rfl

theorem decoded_checks [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
    {ys' : List (Msg FrR G)} (h : decodeSlots (p := r) codec cd slots p = some (ys',q)) :
    FieldWords cd (scalarOffsets slots p) := by
  induction slots generalizing p ys' q with
  | nil => simp [scalarOffsets, FieldWords]
  | cons a slots ih =>
    cases a with
    | g1 =>
      obtain ⟨_,_,_,_,_,_,_,hm,_,_⟩ := decodeSlots_g1_inv _ _ _ _ h
      exact ih hm
    | fr =>
      obtain ⟨_,_,hw,hm,_,_⟩ := decodeSlots_fr_inv _ _ _ _ h
      exact field_cons.mpr ⟨hw, ih hm⟩

theorem inst_all {l : ProofCalldataLayout} {n : Nat} :
    (((List.range n).map (fun i => cdWord cd (l.proofEnd + 32 + 32*i))).all
      (fun w => w.toNat < r)) = true ↔ FieldWords cd (instanceOffsets (l.proofEnd+32) n) := by
  simp [FieldWords, instanceOffsets, List.all_eq_true]

theorem fields_decode (h : WireFacts R) (he : Eligible R cd)
    (holds : Eip2537.Holds (P := P) R.E.g1 c₂ product) (hc : G1CodecLaws R.E.g1)
    (hf : FieldWords cd (checks R.plan.proofLayout R.cfg.numInstances)) :
    ∃ ms iw inst, Decoded R cd ms iw inst := by
  obtain ⟨hi,hf⟩ := field_append.mp hf
  have hall := (inst_all (l := R.plan.proofLayout)).mpr hi
  obtain ⟨ms,hm⟩ := decode_from_checks (R := R)
    (p := R.plan.proofLayout.proofCptr)
    (slots := (RepackedProofLayoutPlan.fromProofLayout R.plan.proofLayout).slots) holds hc he.2 hf
  rw [eipWidthSum_slots_eq_repackedLen, ← h.width, ← h.finish] at hm
  obtain ⟨inst,hinst⟩ := PcsRows.instOfWords?_of_all _ hall
  refine ⟨ms,_,inst,?_,hinst⟩
  have env := he.1
  simp only [envelopeOk, abiHeadOk, Bool.and_eq_true] at env
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄,h₅⟩,h₆⟩,h₇⟩,h₈⟩ := env
  simp [decodeCalldata, h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,guard,hm,hall]

#assert_axioms good_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms decoded_checks [propext, Classical.choice, Quot.sound] native []
#assert_axioms fields_decode [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
