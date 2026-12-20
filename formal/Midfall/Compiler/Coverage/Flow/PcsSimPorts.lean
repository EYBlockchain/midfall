import Midfall.Compiler.Coverage.Flow.PcsSimWindows
import Midfall.Compiler.Coverage.Flow.PcsSimBuffers

/-! Local scalar and point slots are safe. The last three blocks preserve every live source region and marker. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances
open YulSemantics.EVM
open Scope (S E)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open PlanNew (pn)
open Permissions (boundary)
open Opening (Context wordAt unitPoint Point Row)
open Pcs.Render (rotations powerCount)
open PcsProof (atPlan Specs Frame)
open Vm.Execution (selectorSlot resultSlot)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000

noncomputable section

variable {l : Vm.Plan} {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {cs : Source.Table} {ctx : Context} {s t u : State}
    {v : Key} {n a k i j p q m : Nat} {chunks : Array Nat}
    {cfg : VerifierMemoryLayoutConfig} {z : Site} {o : CertOut}
    {δ : Fr r} {pro : Opening.Program}
    {α β γ : Opening.Heap} {P Q : Point} {rows : List Row}
    {es : List CommitmentEntry} {c : CommitmentEntry} {wd : Generator.Word}
    {rs : List Int} {r' : Int}

theorem Geometry.local_safe (h : Geometry z l out bs)
    (hg : z.t+1216 ≤ p ∧ p+n ≤ z.t+1664) : Safe p n := by
  have := h.start
  have := h.theta
  have := h.limit
  have := first_early z
  unfold Safe Permissions.boundary
  omega

theorem Geometry.f_eval (h : Geometry z l out bs) :
    Safe (Interpolation.addr l) 32 := by
  apply h.local_safe
  rw [Interpolation.addr,h.addrs.fEval,pn_offset]
  omega

theorem Geometry.final_safe (h : Geometry z l out bs) :
    Safe (Fused.finalAddr l) 128 := by
  apply h.local_safe
  rw [Fused.finalAddr,h.addrs.finalCom,pn_offset]
  omega

theorem Geometry.v_safe (h : Geometry z l out bs) :
    Safe (Fused.vAddr l) 32 := by
  apply h.local_safe
  rw [Fused.vAddr,h.addrs.v,pn_offset]
  omega

theorem Geometry.final_apart (h : Geometry z l out bs) :
    Outside (Fused.finalAddr l) 128 (Fused.vAddr l) 32 := by
  rw [Outside,Fused.finalAddr,Fused.vAddr,h.addrs.finalCom,h.addrs.v,pn_offset,pn_offset]
  omega

theorem Geometry.layout (h : Geometry z l out bs) : PairInputs.Layout l := by
  have hd := h.addrs
  have := h.start
  have := h.theta
  refine ⟨h.local_safe ?_,h.local_safe ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [PairInputs.lhs,PairInputs.rhs,PairInputs.pi,PairInputs.generator,
      PairInputs.Protected,Fused.vAddr,Fused.finalAddr,Opening.header,h.pair,
      hd.pairingLhs,hd.pairingRhs,hd.pi,hd.x3,hd.vk,hd.finalCom,hd.v,pn_offset,
      VkHeaderSlot.word,vkHeaderG1BaseWord,vkHeaderScalarWords,Outside,Safe,Permissions.boundary]
    omega

theorem Geometry.after_interp (h : Geometry z l out bs)
    (ho : Interpolation.Output ctx l rows s t) (hx : ctx.scratch = Opening.scratch l) :
    Keeps z s.heap t.heap := by
  obtain ⟨_,ha,hb⟩ := ho.writes
  have := h.start
  refine (ha.early ?_).trans (hb.localBand ?_)
  · rw [hx,h.inverse]; omega
  · rw [Interpolation.addr,h.addrs.fEval,pn_offset]; omega

theorem Geometry.after_fused (h : Geometry z l out bs)
    {val : Vm.Term} (ho : Fused.Output l bs m val s t) : Keeps z s.heap t.heap := by
  obtain ⟨_,_,ha,hb,hc⟩ := ho.writes
  refine ((ha.late h.final.ge).trans (hb.localBand ?_)).trans (hc.localBand ?_)
  · rw [Fused.finalAddr,h.addrs.finalCom,pn_offset]; omega
  · rw [Fused.vAddr,h.addrs.v,pn_offset]; omega

theorem Geometry.after_pair (h : Geometry z l out bs)
    {val : Vm.Term} (ho : PairInputs.Output l val P s t) : Keeps z s.heap t.heap := by
  obtain ⟨_,_,ha,hb,hc⟩ := ho.writes
  have := h.start
  refine ((ha.localBand ?_).trans (hb.early ?_)).trans (hc.localBand ?_)
  · rw [PairInputs.lhs,h.addrs.pairingLhs,pn_offset]; omega
  · rw [h.pair]; omega
  · rw [PairInputs.rhs,h.addrs.pairingRhs,pn_offset]; omega

#assert_axioms Geometry.f_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.final_safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.v_safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.after_interp [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.after_fused [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.after_pair [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow

