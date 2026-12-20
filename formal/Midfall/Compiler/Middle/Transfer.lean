import Midfall.Compiler.Middle.Layout

/-! Transport all parser results that the PCS stage needs across the
actual writes. The native dimensions determine the variable-width groups. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Middle

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Lowering.Stage
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Direct (word heap)
open Opening (g1Stored g1Advice tailOf)
open Solidity (Bundle Stamped Protected viewOf Mode)
open Midfall.LoweringV3 (payloadWord PayloadAgrees)

variable {G : Type} {codec : G1Codec G} {vk : VerifyingKey FrR G} {o : CertOut} {l : Vm.Plan}
    {x : SnapXcript r G} {s t u : EvmState} {p q n i : Nat}


variable {w : Weights.Config}

set_option maxHeartbeats 1000000 in
theorem ParserLive.transfer (h : ParserLive codec o.out.plan x s) (hd : Parser.Dimensions vk n x)
    (hl : Layout vk o w) (hf : Preserves o w s t) :
    ParserLive codec o.out.plan x t := by
  have hg := congrArg List.sum hd.groups
  refine ⟨(hf.bytes (hl.atRegion (by simp [regions])) hl.keySize).trans h.key,?_,
    hf.points ?_ h.multiplicities,hf.points ?_ h.products,hf.points ?_ h.helpers,
    hf.points ?_ h.accumulators,hf.points ?_ h.trash,hf.points ?_ h.limbs,
    (hf.word _ (hl.atRegion (by simp [regions]))).trans h.x1,
    (hf.word _ (hl.atRegion (by simp [regions]))).trans h.x2,
    (hf.word _ (hl.atRegion (by simp [regions]))).trans h.x3,
    (hf.word _ (hl.atRegion (by simp [regions]))).trans h.x4,
    (hf.bytes (hl.atRegion (by simp [regions])) (by decide)).trans h.fCom,
    (hf.bytes (hl.atRegion (by simp [regions])) (by decide)).trans h.pi,
    (hf.word _ (hl.atRegion (by simp [regions]))).trans h.offset,?_⟩
  · intro i j Q hj hQ
    exact (hf.bytes (hl.2.2 j (List.mem_of_getElem? hj)) (by decide)).trans (h.advice i j Q hj hQ)
  · rw [List.length_map, hd.mult]
    exact hl.atRegion (by simp [regions])
  · rw [hd.perm]
    exact hl.atRegion (by simp [regions])
  · rw [List.length_flatMap]
    simp only [Array.length_toList,hg]
    exact hl.atRegion (by simp [regions])
  · rw [List.length_map, hd.mult]
    exact hl.atRegion (by simp [regions])
  · rw [hd.trashcans]
    exact hl.atRegion (by simp [regions])
  · rw [Array.length_toList,hd.limbs]
    exact hl.atRegion (by simp [regions])
  · rw [hf.env]
    exact h.qEvals

theorem kept_evals (hd : Parser.Dimensions vk n x) (hl : Layout vk o w)
    (hf : Preserves o w s t) (hm : Weights.TranscriptMemory vk o.out.plan x.trace x.alg s) :
    heap t (pn o.out.plan.memory.xMptr) = frWord x.alg.x ∧
    Weights.stored t (pn o.out.plan.memory.reversedEvalsMptr) (Weights.evaluations vk x.alg) := by
  refine ⟨(hf.word _ (hl.atRegion (by simp [regions]))).trans hm.x, hf.evals ?_ hm.evals⟩
  rw [hd.eval]
  exact hl.atRegion (by simp [regions])

#assert_axioms ParserLive.transfer [propext, Classical.choice, Quot.sound] native []
#assert_axioms kept_evals [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Middle

