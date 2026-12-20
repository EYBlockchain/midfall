import Midfall.Compiler.Coverage.Vm.DirectPrepared
import Midfall.Compiler.Coverage.Vm.LiteralImage
import Midfall.Compiler.Coverage.Vm.StorageAssembly
import Midfall.Compiler.Coverage.Placement
import Midfall.Compiler.Coverage.VkDirect

/-! Direct slot resolution and memory separation follow from the allocated bindings and table layout. -/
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



variable
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}

open Vm.Execution (vkBase)
open Midfall.Generator.PlanNew (pn)
open Midfall.Generator.QuotientFold (sortedNats)
variable {o : Direct.Product} {D : Direct.Structured.Bindings}

theorem layoutImageTyped
    (hg : Direct.Generated gi o) (hf : Relative.Frame gi b cs cfg o.result)
    (hr : Payload.Realized gi b cs cfg o.result)
    (hp : o.result.out.plan.vkMptr = Qvm.Emit.Check.start (schedule gi.vk b cs) gi.cfg.numInstances)
    (hk : o.result.out.plan.vk = Vk.direct (buildOf gi b cs) (Direct.table o.build.gs))
    (hl : o.build.layout = Direct.layoutOf (Vm.frame o.result.out.plan)
      o.result.out.plan.memory (pn o.result.out.plan.vkMptr + 32*31) 0)
    (hc : cfg.quotientStateWords = 2 + o.build.layout.count)
    (hb : Direct.Structured.bindings gi.vk gi.E.delta o.result.out.plan = some D) :
    Writes.Image o.result.out.plan D o.build := by
  have hw := Writes.storage_reserved hf.initial hf.origin hf.allocated hb hf.length
    hf.points hf.capacity hr.reserve.state hr.reserve.stack
  rw [hc] at hw
  have hv : pn o.result.out.plan.vkMptr = vkBase o.result.out.plan := by
    rw [vkBase,hp,hf.origin.addresses.vk]
    rfl
  have h := hg.plan
  refine ⟨hw,h.metaData,by rw [hl]; rfl,h.selector,h.state,h.stack,by rw [hl]; rfl,
    h.challenge,h.result,h.columns,31,?_,?_⟩
  · rw [hl,hv]
    rfl
  · rw [hk,Halo2VerifyingKey.len]
    simp only [Vk.direct,List.length_append,List.length_map,Vk.header_length,
      Direct.table,List.length_zipIdx]
    omega

theorem layoutCheckTyped
    (hg : Direct.Generated gi o) (hf : Relative.Frame gi b cs cfg o.result)
    (hr : Payload.Realized gi b cs cfg o.result)
    (hp : o.result.out.plan.vkMptr = Qvm.Emit.Check.start (schedule gi.vk b cs) gi.cfg.numInstances)
    (hk : o.result.out.plan.vk = Vk.direct (buildOf gi b cs) (Direct.table o.build.gs))
    (hl : o.build.layout = Direct.layoutOf (Vm.frame o.result.out.plan)
      o.result.out.plan.memory (pn o.result.out.plan.vkMptr + 32*31) 0)
    (hc : cfg.quotientStateWords = 2 + o.build.layout.count)
    (hn : o.build.gs.length ≤ o.build.layout.count) :
    Writes.Printed o.build.layout o.build.gs ∧
      o.build.layout.free o.build.yp ∧ o.build.layout.free o.build.dest := by
  obtain ⟨B,hb,he⟩ := hf.toAssembler.assemble (gi := gi) (ar := .qvm o.result)
  have hd := (Decider.assembled hb).2.resolved
  rw [he] at hd
  have hi := layoutImageTyped hg hf hr hp hk hl hc hd
  have hu := Qvm.ready_relative hf.initial o.result.out.plan.vk o.result.out.plan.memory 0
  have ht := Qvm.stream_of_direct hf.initial hu hg.gates
  have hs : o.result.out.plan.sortedSimple = Qvm.columns gi.vk := by
    have ho : (schedule gi.vk b cs).selectors.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    rw [hf.sorted,sortedNats,List.mergeSort_eq_self (· ≤ ·) (ho.imp (fun e => le_of_lt e))]
    rfl
  exact ⟨hi.printed hd ht hs hn,hi.challenge_free,hi.result_free⟩

#assert_axioms layoutImageTyped [propext, Classical.choice, Quot.sound] native []
#assert_axioms layoutCheckTyped [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
