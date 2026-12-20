import Midfall.Compiler.Coverage.Vm.Finalize

/-! The standalone evaluator also materializes and passes its own validator when the plan has a VM. Its external window is exactly the one used by the main verifier. -/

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

variable {r : QuotientRendering} {o : Model} {pcs : List (List String)}
  {builder : Blocks} {phase : List UserPhase} {bases : List (Nat × Bool)}
  {gas₁ gas₂ : Nat} {dig : Word256}

theorem Ready.evaluator (h : Ready s n k cfg l) {z : PlannedQuotient}
    (hq : l.quotient = some z) (builder : Blocks) (arg : ArtifactBuildInputs)
    (trace : Bool) :
    ∃ e, generateQuotientEvaluatorFromPlan builder arg l trace = .ok e ∧
      e.quotientExternal = Artifact.wrapper l ∧ e.quotientProgram = some z.program ∧
      e.memory = l.memory ∧ Halo2QuotientEvaluator.validateLayout e = .ok () := by
  have hq' : l.vmQuotient = .ok z := by rw [LoweringPlan.vmQuotient,hq]
  have hx := h.external
  simp only [generateQuotientEvaluatorFromPlan,LoweringPlan.quotientEvaluatorRendering,hq',
    h.wrapper,bind,Except.bind,pure,Except.pure]
  refine ⟨_,rfl,rfl,rfl,rfl,?_⟩
  simp only [Halo2QuotientEvaluator.validateLayout,h.memory,as_nat,hx.vk,hx.challenges,
    hx.common,hx.decoded,hx.output,hx.disjoint,Bool.not_true,bne_self_eq_false,
    Bool.false_eq_true,ite_false,bind,Except.bind]
  rfl

end Artifact

end Qvm

#assert_axioms Qvm.Artifact.Ready.evaluator [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

