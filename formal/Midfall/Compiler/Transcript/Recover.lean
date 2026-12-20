import Midfall.Compiler.Transcript.Dimensions

/-! Compare the ordered payload of the native trace against the
typed messages of the strict calldata decoder. -/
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


def tags (xs : List (Event G)) := (xs.filterMap Event.wire).map Msg.slot

theorem tags_append (xs ys : List (Event G)) : tags (xs ++ ys) = tags xs ++ tags ys := by
  simp [tags]

theorem tags_squeeze (x : FrR) (xs : List (Event G)) :
    tags (.squeeze x :: xs) = tags xs := rfl

theorem tags_g1 (xs : List G) :
    tags (xs.map Event.point) = List.replicate xs.length WireSlot.g1 := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [List.length_cons, List.replicate_succ, ← ih]
    rfl

theorem tags_fr (xs : List FrR) :
    tags (G := G) (xs.map Event.scalar) = List.replicate xs.length WireSlot.fr := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [List.length_cons, List.replicate_succ, ← ih]
    rfl

theorem advice_width (hf : vk.WellFormed Features.solidity) :
    adviceReadCount vk.cs 1 = vk.cs.numAdviceColumns := by
  have h := congrArg List.length (advicePhaseColumnOrder_of_wellFormed hf)
  rw [length_flatMap_phaseCols, List.length_range] at h
  simp only [adviceReadCount, one_mul]
  exact h

theorem Dimensions.trace_tags {n : Nat} (d : Dimensions vk n x)
    (hf : vk.WellFormed Features.solidity) :
    tags (traceEvents x.trace) = List.replicate (parseTraceReadCount vk) WireSlot.g1 := by
  change tags ((advice x.trace).map Event.point ++ (.squeeze x.trace.theta ::
    (((lookups x.trace).map (·.multiplicities)).map Event.point ++
      (.squeeze x.trace.beta :: .squeeze x.trace.gamma ::
      ((products x.trace).map Event.point ++ (((lookups x.trace).flatMap helperGroup).map Event.point ++
      (.squeeze x.trace.trashChallenge :: ((trash x.trace).map Event.point ++ [.squeeze x.trace.y])))))))) = _
  simp only [tags_append, tags_squeeze, tags_g1, d.adv, List.length_map, d.mult, d.perm,
    d.helpers, d.trashcans, show tags (G := G₁) [] = [] from rfl, List.append_nil]
  simp only [parseTraceReadCount, advice_width hf, List.replicate_add, List.append_assoc]
  rfl

theorem Dimensions.full_tags {plan : RepackedProofLayoutPlan}
    (d : Dimensions vk plan.numPointSets x) (hf : vk.WellFormed Features.solidity)
    (hc : NativeSchedule.Counts vk plan) :
    tags (events vk x) = plan.slots := by
  rw [events, tags_append, d.trace_tags hf, tags_append, algebraEvents, tags_append,
    tags_g1, Array.length_toList, d.limbs, tags_squeeze, tags_fr, d.eval,
    tailEvents, tags_append, tags_append, tags_fr, d.sets]
  rw [RepackedProofLayoutPlan.slots, ← hc.commitments, ← hc.evals, List.replicate_add]
  simp only [List.append_assoc]
  rfl

variable [DecidableEq G₂]

structure Witness (R : Render r G₁ G₂ Gₜ) (cd : Bytes) (ms : List (Msg FrR G₁))
    (iw : Array Word256) (inst : Array FrR) (x : SnapXcript r G₁) : Prop where
  decoded : Decoded R cd ms iw inst
  count : inst.size = R.cfg.numInstances
  native : ∃ t₁ t₂ t₃, Reads R inst ms x t₁ t₂ t₃
  dimensions : Dimensions R.vk R.nSets x
  wire : (events R.vk x).filterMap Event.wire = ms
  flow : ∃ t, Flow R.E.g1 (boot R.E.g1 R.vk inst (transcriptOf R.E keccak256 ms)) (events R.vk x) t
  truncation : x.r.x3 = truncate R.E.field.numBits x.r.x3raw

omit [DecidableEq G₂] in
theorem recover_from (h : ReadFacts gi b) (hc : LoweringV3.G1CodecHeadlineLaws gi.E.g1)
    (hd : Decoded (renderOf gi b.base.output) cd ms iw inst) :
    ∃ x, Witness (renderOf gi b.base.output) cd ms iw inst x := by
  let R := renderOf gi b.base.output
  obtain ⟨x, hx⟩ := total_from h hc hd
  obtain ⟨t₁,t₂,t₃,hr⟩ := parts (R := R) hx
  have hi : inst.size = R.cfg.numInstances := decoded_inst_size hd
  have d := hr.dimensions h.wf h.columns h.suitable.2.1 (by rw [hi]; exact h.suitable.2.2.1)
  obtain ⟨_,_,hcs,_⟩ := Weights.check_ok h.suitable.2.1
  obtain ⟨flow,_,h3,_⟩ := hr.flow h.wf h.columns hcs
  have ht := d.full_tags (plan := RepackedProofLayoutPlan.fromProofLayout R.plan.proofLayout)
    h.wf ((NativeSchedule.check_iff _ _).mp h.schedule)
  have hw := flow.wire_eq hc (cursor_start _ _ _ _) (ht.trans (decodeCalldata_slots hd).symm)
  exact ⟨x,hd,hi,⟨_,_,_,hr⟩,d,hw,⟨_,flow⟩,h3⟩

theorem recover (h : Protected gi m b) (hc : LoweringV3.G1CodecHeadlineLaws gi.E.g1)
    (hd : Decoded (renderOf gi b.base.output) cd ms iw inst) :
    ∃ x, Witness (renderOf gi b.base.output) cd ms iw inst x :=
  recover_from (readFacts h) hc hd

#assert_axioms Dimensions.full_tags [propext, Classical.choice, Quot.sound] native []
#assert_axioms recover_from [propext, Classical.choice, Quot.sound] native []
#assert_axioms recover [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
