import Midfall.Compiler.Coverage.Flow.Return
import Midfall.Compiler.Decider.Read

/-! The transcript, interpolation and live-memory checks are consequences of lowering. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Solidity (Bundle)
open DeciderRequest (Input)

variable {R : Render r G₁z G2fold G₁z} {z : Site} {cfg : VerifierMemoryLayoutConfig}
  {fuel : Nat} {b : Bundle} {gi : DeciderRequest.Model} {q : Input} {t : Decider.Target}
  {a k : Nat} {cs : Array Nat}

open PlanNew (pn)

theorem weight_check {vk : Key} {l : Vm.Plan} {pv : PlanView} {table : Source.Table}
    (h : Weights.Checked vk l pv table) : Weights.stageCheck vk l pv table = true := by
  obtain ⟨hfit,hout,hpr,hd,hh,⟨g,hg⟩,⟨f,hf,hb⟩,hc⟩ := h
  simp only [Weights.stageCheck,Bool.and_eq_true,decide_eq_true_eq,hg,hf,hc,Parity.body_self]
  exact ⟨⟨⟨⟨⟨⟨⟨hfit,hout⟩,hpr⟩,hd⟩,hh⟩,rfl⟩,hb⟩,True.intro⟩

theorem Planned.weights (h : Planned q a cs k cfg b)
    (hd : q.Denotes t gi) (hb : Decider.Plan gi t.mode b) :
    Weights.Checked gi.vk b.base.output.out.plan (Solidity.viewOf gi b.base)
      (constTableOf b.base.output.out.model) := by
  have ht := h.taken hd hb
  have hw := h.origin.weights ht
  have hs := h.hits hb
  refine ⟨?_,h.origin.outputs,h.origin.protected (h.shape hd hb) ht rfl,?_,?_,hs.gas,?_,?_⟩
  · unfold Solidity.viewOf; rw [hw]
    exact h.weights_fit hd hb
  · exact ⟨hb.env.domainN.2,hb.env.domainN.1.trans (congrArg (fun i => 2^i) hb.env.domainN.2),
      hb.env.omegaInvMul,hb.env.omegaOrder.pow_eq_one⟩
  · refine ⟨?_,hb.key.omega,?_⟩
    · rw [hb.env.baryWeight]
      exact hb.key.nInv
    · have he : (renderOf gi b.base.output).plan.meta_.rotationLast.natAbs =
          (Solidity.viewOf gi b.base).numNegLagranges := (Syntax.assembly (built hb.lowered)).lagrange.symm
      have hk := hb.key.omegaInvToL
      rw [he] at hk
      exact hk
  · refine ⟨a,?_,?_⟩
    · rw [hd.fields.1]
      exact h.blind
    · unfold Solidity.viewOf; rw [hw]
      exact site_rotation (q := q) (cs := cs) (k := k) (b := b)
  · unfold Solidity.viewOf; rw [hw]
    exact hs.weights ht

theorem Planned.middle (h : Planned q a cs k cfg b)
    (hd : q.Denotes t gi) (hb : Decider.Plan gi t.mode b)
    (h31 : 31 ≤ b.base.output.out.plan.vk.constants.length)
    (hs : b.base.output.out.plan.sortedSimple.length ≤ q.key.cs.numSimpleSelectors) :
    Middle.check gi b = true := by
  have hr := return_safe h.origin (built hb.lowered) hs
  apply Bool.and_eq_true_iff.mpr
  refine ⟨weight_check (h.weights hd hb),decide_eq_true ?_⟩
  change Middle.Layout gi.vk b.base.output
    (Weights.config b.base.output.out.plan (renderOf gi b.base.output).pv)
  rw [h.origin.weights (h.taken hd hb)]
  exact h.origin.layout (h.shape hd hb) hr h31 _

#assert_axioms Planned.middle [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
