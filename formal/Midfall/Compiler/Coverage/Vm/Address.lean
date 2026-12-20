import Midfall.Compiler.Coverage.Vm.Artifact

/-! Address and size facts used by both the verifier and optional quotient evaluator. These use the actual memory allocated for each candidate, including relocated PCS scratch. -/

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

def wrapper (l : Vm.Plan) :=
  quotientExternalFrameFromBounds (pn l.vkMptr) l.vk.len (pn l.memory.reversedEvalsMptr)
    l.meta_.numEvals l.sortedSimple.length

theorem challenge_at (s : Streams) (n k v : Nat) (x : Halo2VerifyingKey)
    (cfg : VerifierMemoryLayoutConfig) :
    (Spill.adjust (Layout.allocated s n k x v cfg)).challengeMptr =
      Layout.atOffset (alignUp (v + x.len) 32) := by
  change Layout.atOffset (alignUp (pn (Layout.atOffset v) + x.len) 32) = _
  rw [Flow.pn_offset]

theorem Ready.challenge (h : Ready s n k cfg l) :
    pn l.data.challengeMptr = alignUp (pn l.vkMptr + l.vk.len) 32 := by
  rw [h.assigned,h.key]
  change pn l.memory.challengeMptr = _
  rw [h.origin.memory,challenge_at,Flow.pn_offset,Flow.pn_offset]
  rfl

theorem Ready.order (h : Ready s n k cfg l) :
    pn l.vkMptr + l.vk.len ≤ pn l.data.challengeMptr := by
  rw [h.challenge,alignUp]; omega

theorem Ready.total (h : Ready s n k cfg l) :
    l.proofLayout.commitmentG1Count = s.commitments.length := by
  rw [h.origin.offsets]
  exact Nat.add_right_cancel (show _ + 2 = _ + 2 from WirePlan.total_g1 s _ _ _)

theorem Ready.selector (h : Ready s n k cfg l) :
    l.memory.selectorAccMptr = alignUp
      (pn l.data.commsMptrBase + l.proofLayout.commitmentG1Count * 128) 32 := by
  rw [h.origin.scratch.selector,h.total,h.assigned]
  change _ = alignUp (pn l.memory.commsMptrBase + s.commitments.length * 128) 32
  rw [h.origin.addresses.comms,Flow.pn_offset]
  rfl

theorem Ready.wrapper (h : Ready s n k cfg l) :
    l.quotientExternalFrame = .ok (Artifact.wrapper l) := by
  rw [LoweringPlan.quotientExternalFrame,quotientExternalFrame,Artifact.wrapper,h.key,
    h.origin.addresses.reversedEvals]
  show (do
    let b ← (Layout.atOffset (WirePlan.top s n k)).value.asUsize
    let e ← (Layout.atOffset ((site s n k l.vk.len).t + 7040)).value.asUsize
    pure (quotientExternalFrameFromBounds b l.vk.len e l.meta_.numEvals
      l.sortedSimple.length)) = _
  rw [Layout.as_size,Layout.as_size,Flow.pn_offset,Flow.pn_offset]
  rfl

structure Locations (l : Vm.Plan) : Prop where
  evals : pn l.data.reversedEvalsMptr = pn l.memory.reversedEvalsMptr
  common : pn l.data.thetaMptr = alignUp (pn l.data.challengeMptr + 0) 32
  instance_ : pn l.memory.instanceEvalMptr = pn l.data.thetaMptr + 992
  last : pn l.memory.reversedEvalsMptr = pn l.data.thetaMptr + 7040
  empty : numUserChallengesOf l.meta_ = 0
  bound : l.memory.quotientReturnMptr + (2*32 + l.sortedSimple.length*32) ≤ pn l.vkMptr

theorem Ready.locations (h : Ready s n k cfg l) : Locations l := by
  have hm : pn l.data.thetaMptr = (site s n k l.vk.len).t := by
    rw [h.assigned]
    change pn l.memory.thetaMptr = _
    rw [h.origin.addresses.theta,Flow.pn_offset]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [h.assigned]; rfl
  · rw [hm,h.challenge,h.key,Flow.pn_offset]; rfl
  · rw [hm,h.origin.addresses.instanceEval,Flow.pn_offset]
  · rw [hm,h.origin.addresses.reversedEvals,Flow.pn_offset]
  · rw [h.origin.metadata]; rfl
  · rw [h.origin.scratch.qreturn,h.selectors,h.key,Flow.pn_offset,WirePlan.top]
    omega

end Artifact

end Qvm

#assert_axioms Qvm.Artifact.challenge_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.Ready.challenge [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.Ready.order [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.Ready.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.Ready.selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.Ready.wrapper [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.Ready.locations [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

