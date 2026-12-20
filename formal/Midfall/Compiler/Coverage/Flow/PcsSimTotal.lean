import Midfall.Compiler.Coverage.Flow.PcsSimLowered

/-! Uniform stage and read checks for the QVM and Direct production verifier assemblies. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

noncomputable section

variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}

theorem Assembly.pcsMemory (h : Assembly q t gi b cs cfg B) :
    memoryRequirements B.base.output.out.plan.meta_ B.base.output.out.plan.data =
      .ok B.base.output.out.plan.memory.pcs :=
  Flow.PcsSim.lowered h.plan.lowered

/-- All PCS evidence is constructed from the verifier assembly and the advertised
query-site condition. In particular neither an intermediate grouping nor a successful
checker run is an argument. -/
theorem Assembly.pcsTotal (h : Assembly q t gi b cs cfg B) (hs : Payload.Sites gi.vk b cs) :
    ∃ out bs, PcsReceipt gi B out bs := by
  obtain ⟨out,bs,hp⟩ := h.pcsPlan
  exact ⟨out,bs,h.pcs hs hp h.pcsMemory⟩

theorem Assembly.stagesTotal {fuel : Nat} (h : Assembly q t gi b cs cfg B)
    (hs : Payload.Sites gi.vk b cs) (hf : Flow.flowFuel q.key q.instances ≤ fuel) :
    Decider.stageCheck fuel gi B = true ∧
      Decider.readCheck fuel (renderOf gi B.base.output) = true := by
  obtain ⟨_,_,hp⟩ := h.pcsTotal hs
  exact h.stages hp.markers hp.opening hf

#assert_axioms Assembly.pcsMemory [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.pcsTotal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.stagesTotal [propext, Classical.choice, Quot.sound] native []
end

end Midfall.CheckedGenerator.Coverage
