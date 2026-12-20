import Midfall.Compiler.Coverage.SyntaxStageGeometry

/-! Derive permission-analysis helper resolution from the routine checks on the actual program. -/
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


def loadedKey (B : Bundle) : Permissions.Cell :=
  payload (vkBase B.base.output.out.plan) B.base.output.out.plan.vk.len

def ongoing (B : Bundle) (xs : Vars) (h : Heap) : Prop :=
  Keys.Active xs ∧ Saved (loadedKey B) h

theorem Assembly.vk_start (h : Assembly q t gi b cs cfg B) :
    vkBase B.base.output.out.plan = (staging q gi b cs B).v := by
  rw [vkBase,h.planned.origin.addresses.vk,Flow.pn_offset]
  rfl

theorem Assembly.vk_floor (h : Assembly q t gi b cs cfg B) :
    boundary ≤ vkBase B.base.output.out.plan := by
  rw [h.vk_start]
  exact (show boundary ≤ 5472 by decide).trans (Ending.low _)

theorem Assembly.inverse_space (h : Assembly q t gi b cs cfg B) :
    boundary ≤ Opening.scratch B.base.output.out.plan ∧
    Away (loadedKey B) (Opening.scratch B.base.output.out.plan) 192 := by
  have hh : 5472 ≤ vkBase B.base.output.out.plan := by rw [h.vk_start]; exact Ending.low _
  have hs : Opening.scratch B.base.output.out.plan = vkBase B.base.output.out.plan - 256 := by
    rw [Opening.scratch,vkBase,h.planned.origin.memory]
    rfl
  rw [hs]
  change 4096 ≤ vkBase B.base.output.out.plan-256 ∧ _
  refine ⟨by omega,.inr ?_⟩
  change vkBase B.base.output.out.plan-256+192 ≤ vkBase B.base.output.out.plan
  omega

structure Ready (key : Option (List UInt8)) (B : Bundle) (whole : Source.Body) : Prop where
  parser : Decider.Routine.parserCheck boundary whole = true
  batch : Batch.Book [hoist evm whole]
  fails : Fails key [hoist evm whole]
  external : Syntax.Access.External key [hoist evm whole]
  finish : Decider.Routine.finalCheck B.base.output.out.plan whole = true

theorem Assembly.ready (h : Assembly q t gi b cs cfg B)
    (hc : routineCheck gi B whole = true) : Ready key B whole := by
  simp only [routineCheck,Bool.and_eq_true] at hc
  have hp := hc.1.1.1.1
  change Decider.Routine.parserCheck B.base.output.out.plan.memory.transcriptMptr whole = true at hp
  rw [h.planned.origin.addresses.transcript] at hp
  obtain ⟨hl,ha⟩ := h.inverse_space
  exact ⟨hp,Batch.Book.checked hc.1.1.2,fails hp,(helpers hp hc.1.2 hl ha).1,hc.2⟩

#assert_axioms Assembly.vk_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.vk_floor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.inverse_space [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.ready [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
