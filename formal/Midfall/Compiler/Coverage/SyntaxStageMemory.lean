import Midfall.Compiler.Coverage.SyntaxStageProgram

/-! Discharge the production permission check for the exact parsed released Solidity. -/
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

open YulSemantics (hoist)
open Syntax.Access Permissions
open Syntax.Envelope

variable {key : Option (List UInt8)} {fs : Funs} {whole : Source.Body} {xs : Vars} {heap : Heap}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}
    {v : Decider.Variant} {fuel : Nat} {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

open Vm.Execution (vkBase)
open Decider (routineCheck functions preload carryCode parsing afterRows afterKey)


theorem Assembly.measuredBound (h : Assembly q t gi b cs cfg B)
    (hs : Payload.Sites gi.vk b cs) : measured q gi b B ≤ 2^108 := by
  have hh := h.planned
  have ht := Syntax.small hh.initial hh.points h.realized.short
  have hc := Syntax.Limits.smoke_bound hh.origin ht h.realized.reserve.syntax_ok
  have hp : pcsDepth gi B ≤ 2^36 := h.pcsBudgetSmall hs
  have hi := hh.initial.key.instances
  have hb := hh.initial.dimensions.blind.2
  unfold measured
  apply max_le
  · simp only [Syntax.Smoke.size,Constructor.Layout.words,
      Syntax.Assembly.smokeBytes h.published.model]
    omega
  · unfold traceDepth weightDepth Flow.flowFuel
    omega

theorem Assembly.memory (h : Assembly q t gi b cs cfg B)
    (hp : PcsReceipt gi B out bs)
    (f : CheckedText gi B v) (hc : Code gi B v) (st : Decider.Stages fuel gi B)
    (hn : AllowedNumerator B v (Decider.program gi B v))
    (hf : measured q gi b B ≤ fuel) :
    Decider.memoryCheck fuel B.base.output.out.plan.vk.runtimeBytes
      v.pin (loaded gi B v) = true := by
  have plan := h.filePlan hp
  have ho := Syntax.Smoke.checked h.constructorAligned (v := loaded gi B v)
    plan.published plan.origin plan.small plan.reserve rfl rfl
  have hl := (Syntax.Smoke.profile plan.published plan.origin plan.small plan.reserve).1.fits
  have hu := max_le_iff.mp hf
  have hr := check_program (CheckedText.safe plan f) plan.published.params st
  have hv := h.programAccess hr hp hn hu.2
  simp only [Decider.memoryCheck,Evaluator.checkAt,ho.2,FilePlan.front plan,
    CheckedText.inlined plan f st.last hc,Bool.and_eq_true]
  exact ⟨⟨⟨⟨constructorGuard _,h.firstAccess⟩,Ctor.code_ok hl hu.1⟩,
    abi_ok _ (by have := hu.1; omega)⟩,hv⟩

#assert_axioms Assembly.measuredBound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.memory [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
