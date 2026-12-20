import Midfall.Compiler.Coverage.Vm.Address

/-! A copied external evaluator frame contains exactly the required key, common challenge window and decoded evaluations, and is disjoint from the output range. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Artifact

open Midfall.Instances Midfall.Generator.Certified Midfall.Yul
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {gi : DeciderRequest.Model} {fp : H256}
  {r₀ : Release.Pinned.Request} {target : Codegen.Target}
  {r₁ : DeciderRequest.Input} {mode : Decider.Target}
  {n k b u t : Nat} {cs : Array Nat} {s : Streams} {l : Vm.Plan}
  {cfg : VerifierMemoryLayoutConfig} {x : Halo2VerifyingKey} {p : Ptr}
  {i : Vk.Inputs} {m : VerifierMemoryLayout} {a : ConstraintSystemMeta} {d : Data}
  {qs : QuotientComputationBlocks} {flags : RenderFlags} {arg : ArtifactBuildInputs}
  {ev : QuotientExternal}

structure External (l : Vm.Plan) (ev : QuotientExternal) : Prop where
  vk : ev.validateContains "VK payload" (pn l.vkMptr) l.vk.len = .ok ()
  challenges : ev.validateContains "user challenge block" (pn l.data.challengeMptr)
    (numUserChallengesOf l.meta_ * Generator.wordBytes) = .ok ()
  common : ev.validateContains "quotient challenge/common slots" (pn l.data.thetaMptr)
    (pn l.memory.instanceEvalMptr + Generator.wordBytes - pn l.data.thetaMptr) = .ok ()
  decoded : ev.validateContains "decoded proof evaluations" (pn l.data.reversedEvalsMptr)
    (l.meta_.numEvals * Generator.wordBytes) = .ok ()
  output : ev.outputLen = 2 * Generator.wordBytes + l.sortedSimple.length * Generator.wordBytes
  disjoint : ev.disjointRange l.memory.quotientReturnMptr
    (2 * Generator.wordBytes + l.sortedSimple.length * Generator.wordBytes) = true

theorem contains {x i n : Nat} (ha : x = ev.frameBase) (h : x ≤ i)
    (ht : i + n ≤ ev.frameEnd) (name : String) : ev.validateContains name i n = .ok () := by
  subst x
  simp [QuotientExternal.validateContains,QuotientExternal.containsRange,h,ht]

theorem Ready.external (h : Ready s n k cfg l) : External l (Artifact.wrapper l) := by
  let e := Artifact.wrapper l
  have hv : pn l.vkMptr = e.frameBase := rfl
  have he : e.frameEnd = max (pn l.vkMptr + l.vk.len)
      (pn l.memory.reversedEvalsMptr + l.meta_.numEvals * 32) := by
    change pn l.vkMptr + (max (pn l.vkMptr + l.vk.len)
        (pn l.memory.reversedEvalsMptr + l.meta_.numEvals * 32) - pn l.vkMptr) = _
    omega
  have hw : pn l.vkMptr + l.vk.len ≤ e.frameEnd := he ▸ le_max_left _ _
  have hr : pn l.memory.reversedEvalsMptr + l.meta_.numEvals * 32 ≤ e.frameEnd :=
    he ▸ le_max_right _ _
  obtain ⟨ha,hc,hi,hl,hn,hb⟩ := h.locations
  have hs := h.order
  have hθ : pn l.data.challengeMptr ≤ pn l.data.thetaMptr := by
    rw [hc,alignUp]; omega
  refine ⟨contains hv le_rfl hw _,contains hv ?_ ?_ _,contains hv ?_ ?_ _,
    contains hv ?_ ?_ _,rfl,?_⟩
  · omega
  · rw [hn,Nat.zero_mul]; omega
  · omega
  · change pn l.data.thetaMptr + (pn l.memory.instanceEvalMptr + 32 - pn l.data.thetaMptr) ≤ _
    omega
  · omega
  · rw [ha]; exact hr
  · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true hb))

end Artifact

end Qvm

#assert_axioms Qvm.Artifact.contains [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.Ready.external [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

