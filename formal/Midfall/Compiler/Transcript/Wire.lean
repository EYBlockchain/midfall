import Midfall.Compiler.Transcript.Flow

/-! Recover the typed input consumed by a flow from its wire shape and
cursor. Equality of shapes alone would not identify equal-width values. -/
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


def Event.wire : Event G → Option (Msg FrR G)
  | .point p => some (.g1 p)
  | .scalar z => some (.fr z)
  | .squeeze _ => none

def Cursor (E : VerifierEnv r G₁ G₂ Gₜ) (t : Transcript) (ms : List (Msg FrR G₁)) : Prop :=
  ∃ pref : Bytes, t.buffer = pref ++ wireMsgs E ms ∧ t.pos = pref.size

theorem cursor_start (E : VerifierEnv r G₁ G₂ Gₜ) (vk : VerifyingKey FrR G₁)
    (inst : Array FrR) (ms : List (Msg FrR G₁)) :
    Cursor E (boot E.g1 vk inst (transcriptOf E keccak256 ms)) ms := by
  refine ⟨Bytes.empty, ?_, rfl⟩
  rw [bytes_empty_append_local, wireMsgs_eq_fold]
  rfl

theorem cursor_squeeze {x : FrR} (hs : (tmSqueezeChallenge (p := r)).run t = .ok (x,u))
    (h : Cursor E t ms) : Cursor E u ms := by
  obtain ⟨p,hb,hp⟩ := h
  obtain ⟨_,_,_,hb',hp'⟩ := squeeze_facts hs
  exact ⟨p,hb'.trans hb,hp'.trans hp⟩

theorem cursor_point {x y : G₁} (hc : LoweringV3.G1CodecHeadlineLaws E.g1)
    (h : Cursor E t (.g1 x :: ms)) (hr : (tmRead (hashableG1 E.g1)).run t = .ok (y,u)) :
    x = y ∧ Cursor E u ms := by
  obtain ⟨p,hb,hp⟩ := h
  rw [wireMsgs_cons, ← ByteArray.append_assoc] at hb
  obtain ⟨z, he, hz, hz'⟩ := tmRead_g1_run E.g1 t p (wireMsgs E ms) x hb hp
    hc.compressedEncoderFirst hc.compressedWidth
  rw [hr, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨rfl, p ++ E.g1.toCompressed y, hz'.trans hb,
    by rw [hz, ByteArray.size_append, hc.compressedWidth]⟩

set_option maxHeartbeats 700000 in
theorem cursor_scalar {x y : FrR}
    (h : Cursor E t (.fr x :: ms)) (hr : (tmRead (hashableFr (p := r))).run t = .ok (y,u)) :
    x = y ∧ Cursor E u ms := by
  obtain ⟨p,hb,hp⟩ := h
  rw [wireMsgs_cons] at hb
  have hw := frToRepr_size x
  let suffix := wireMsgs E ms
  change t.buffer = p ++ (frToRepr x ++ suffix) at hb
  have hbt : bytesTake t.buffer t.pos 32 = some (frToRepr x) := by
    rw [hb, hp, ← Nat.add_zero p.size, Midfall.bytesTake_append_right _ _ _ _
      (by rw [ByteArray.size_append, hw]; omega), Midfall.bytesTake_append_left _ _ _ _
      (by rw [hw]), ← hw, TranscriptRows.bytesTake_whole]
  obtain ⟨z,he,hz,hz'⟩ := tmRead_run_ok (hashableFr (p := r)) t (frToRepr x) x hbt
    (by rw [hashableFr_readRepr?]; exact frOfRepr_frToRepr (by decide) x)
  rw [hr, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨rfl, p ++ frToRepr y, ?_, ?_⟩
  · rw [hz', hb, ByteArray.append_assoc]
  · rw [hz, hp, ByteArray.size_append, hw]
    rfl

theorem Flow.wire_eq {es : List (Event G₁)} (hc : LoweringV3.G1CodecHeadlineLaws E.g1)
    (e : Flow E.g1 t es u) (h : Cursor E t ms)
    (shape : (es.filterMap Event.wire).map Msg.slot = ms.map Msg.slot) :
    es.filterMap Event.wire = ms := by
  induction e generalizing ms with
  | nil => simpa using shape.symm
  | squeeze he _ ih => exact ih (cursor_squeeze he h) shape
  | @point p a b d rest he _ ih =>
    cases ms with
    | nil => cases shape
    | cons m ms =>
      cases m with
      | fr => cases shape
      | g1 x =>
        obtain ⟨rfl, h'⟩ := cursor_point hc h he
        exact congrArg (Msg.g1 x :: ·) (ih h' (List.cons.inj shape).2)
  | @scalar p a b d rest he _ ih =>
    cases ms with
    | nil => cases shape
    | cons m ms =>
      cases m with
      | g1 => cases shape
      | fr x =>
        obtain ⟨rfl, h'⟩ := cursor_scalar h he
        exact congrArg (Msg.fr x :: ·) (ih h' (List.cons.inj shape).2)

#assert_axioms cursor_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Flow.wire_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
