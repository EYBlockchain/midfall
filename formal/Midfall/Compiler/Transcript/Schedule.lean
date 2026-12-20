import Midfall.Compiler.Admission
import Midfall.Compiler.Opening.Live

/-! Prefix totality is obtained from the actual native read schedule. The
argument works for either quotient emitter without a V3 QVM premise. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parser

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3 Midfall.LoweringV3.TranscriptRows
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Midfall.CheckedGenerator.Solidity

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
  {b : Bundle} {cd : Bytes} {ms : List (Msg FrR G₁)} {iw : Array Word256} {inst : Array FrR}

theorem counts (check : NativeSchedule.check R.vk R.plan.proofLayout = true) :
    PlanReadCounts R := by
  have hc := (NativeSchedule.check_iff _ _).mp check
  obtain ⟨_, chunks, _, hh, _⟩ := NativeSchedule.pointSetCount?_some hc.points
  constructor
  · rw [← hc.commitments]
    unfold parseTraceReadCount adviceReadCount lookupCommitReadCount planPrefixG1Count
    rw [hh, lookupChunkNum_sum_eq_of_chunkedOf _ 1 _ _ hh]
    simp only [Option.getD_some, one_mul]
    rfl
  · intro u
    rw [← hc.evals]
    unfold NativeSchedule.evalCount planNumEvals lookupEvalCount
    rw [hh, lookupChunkNum_sum_eq_of_chunkedOf _ 3 _ _ hh]
    simp only [Option.getD_some, show (instanceShape u).size = 1 from rfl, one_mul]
    rfl

variable [DecidableEq G₂]

/-- The transcript depends only on wire layout and the native schedule.
In particular it is independent of the location of the numerator. -/
structure ReadFacts (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Prop where
  wf : gi.vk.WellFormed Features.solidity
  columns : gi.vk.cs.numInstanceColumns = 2
  wire : WireFacts (renderOf gi b.base.output)
  schedule : NativeSchedule.check gi.vk b.base.output.out.plan.proofLayout = true
  suitable : Suitable gi b

theorem readFacts (h : Protected gi m b) : ReadFacts gi b :=
  ⟨h.source.common.shape.wf,h.source.common.shape.instShape.1,h.source.common.wire,
    h.source.schedule,h.suitable⟩

omit [DecidableEq G₂] in
theorem total_from (h : ReadFacts gi b) (hc : LoweringV3.G1CodecHeadlineLaws gi.E.g1)
    (hd : Decoded (renderOf gi b.base.output) cd ms iw inst) :
    ∃ x, snapshotXcriptRun gi.E keccak256 gi.vk inst ms
      b.base.output.out.plan.proofLayout.qEvals.itemCount = .ok x := by
  let R := renderOf gi b.base.output
  have hs := xcriptSchedule_of_planReadCounts R keccak256 cd (counts h.schedule)
  obtain ⟨QAdv, QMult, QPerm, QLook, QTrash, Qg, Qi, Qa, Qf, Qc, Qp, Ql, Qt, qs,
    fCom, pi, hms, hAdv, hMult, hPerm, hLook, hTrash, hQ, hI, hA, hF, hC, hP, hL, hT,
    hQs⟩ := hs ms iw inst hd
  have hf : R.vk.WellFormed Features.solidity := h.wf
  have hnc : R.vk.cs.numInstanceColumns = 2 := h.columns
  have hinstQ : ∀ q ∈ R.vk.cs.instanceQueries.toList, ¬ q.1.index < 1 → q.1.index = 1 :=
    fun q hq hge => instanceQueries_index_eq_one R.vk hf hnc hq hge
  have hi : inst.size < 2 ^ 31 := by
    rw [decoded_inst_size hd]
    exact h.suitable.2.2.1
  have hp := h.wire.fieldBound.le
  obtain ⟨s2, t2, hrun, hbuf, hpos⟩ :=
    snapshotAlgebraRun_ok_of_schedule R.E keccak256 R.vk inst hf hnc.symm hinstQ hi hp
      hc.compressedEncoderFirst hc.compressedWidth
      QAdv QMult QPerm QLook QTrash Qg Qi Qa Qf Qc Qp Ql Qt qs fCom pi R.nSets ms hms
      hAdv hMult hPerm hLook hTrash hQ hI hA hF hC hP hL hT hQs
  exact snapshotXcriptRun_of_algebra R.E keccak256 R.vk inst ms R.nSets s2 t2 hrun
    (wireMsgs R.E (xcriptPt QAdv QMult QPerm QLook QTrash ++ xcriptRa Qg Qi Qa Qf Qc Qp Ql Qt))
    fCom pi qs hQs hbuf hpos hc.compressedEncoderFirst hc.compressedWidth hp

theorem total (h : Protected gi m b) (hc : LoweringV3.G1CodecHeadlineLaws gi.E.g1)
    (hd : Decoded (renderOf gi b.base.output) cd ms iw inst) :
    ∃ x, snapshotXcriptRun gi.E keccak256 gi.vk inst ms
      b.base.output.out.plan.proofLayout.qEvals.itemCount = .ok x :=
  total_from (readFacts h) hc hd

structure Reads (R : Render r G₁ G₂ Gₜ) (inst : Array FrR) (ms : List (Msg FrR G₁))
    (x : SnapXcript r G₁) (t₁ t₂ t₃ : Transcript) : Prop where
  parse : (parseTrace R.E.g1 Features.solidity R.vk #[#[1]] #[#[inst]]).run
    (transcriptOf R.E keccak256 ms) = .ok (x.trace,t₁)
  algebra : (Halo2.Verifier.readAlgebra R.E.g1 Features.solidity R.vk
    x.trace.permutations x.trace.lookups x.trace.trashcans 1 1 #[#[inst]]).run t₁ =
    .ok (x.alg,t₂)
  openings : (pcsReads R.E.g1 R.E.field Features.solidity R.nSets).run t₂ = .ok (x.r,t₃)
  complete : t₃.assertEmpty = .ok ()

omit [DecidableEq G₂] in
theorem parts {x : SnapXcript r G₁}
    (hx : snapshotXcriptRun R.E keccak256 R.vk inst ms R.nSets = .ok x) :
    ∃ t₁ t₂ t₃, Reads R inst ms x t₁ t₂ t₃ := by
  unfold snapshotXcriptRun at hx
  simp only [bind, Except.bind, pure, Except.pure] at hx
  cases h₂ : snapshotAlgebraRun R.E keccak256 R.vk inst ms with
  | error => rw [h₂] at hx; cases hx
  | ok p =>
    obtain ⟨a,t₂⟩ := p
    rw [h₂] at hx
    dsimp only at hx
    cases h₃ : (pcsReads R.E.g1 R.E.field Features.solidity R.nSets).run t₂ with
    | error => rw [h₃] at hx; cases hx
    | ok p =>
      obtain ⟨k,t₃⟩ := p
      rw [h₃] at hx
      dsimp only at hx
      cases hem : t₃.assertEmpty with
      | error => rw [hem] at hx; cases hx
      | ok u =>
        rw [hem] at hx
        cases hx
        obtain ⟨t₁, htr, hr⟩ := snapshotAlgebraRun_readAlgebra _ _ _ _ _ _ _ h₂
        exact ⟨_, _, _, snapshotTraceRun_parseTrace _ _ _ _ _ _ _ htr, hr, h₃, hem⟩

#assert_axioms counts [propext, Classical.choice, Quot.sound] native []
#assert_axioms total_from [propext, Classical.choice, Quot.sound] native []
#assert_axioms total [propext, Classical.choice, Quot.sound] native []
#assert_axioms parts [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
