import Midfall.Compiler.Coverage.Flow.WeightCode
import Midfall.Compiler.Decider.Read

/-! Bounds for the interpolation window, including the zero-instance case. -/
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

theorem Site.edge_low (z : Site) : z.t + 7040 ≤ z.edge := by
  have := z.evals_le
  unfold edge
  omega

theorem Site.edge_high (z : Site) : z.edge ≤ selBase z.s z.a := selector_bound _ _

theorem Planned.edge_cap (h : Planned q a cs k cfg b) : (site q a cs k b).edge < 2^210 := by
  have ht := h.initial.top_bound h.points
  have hi := h.initial.key.instances
  have hp := h.initial.commitments
  have he := h.initial.evals
  have hl := h.capacity
  simp only [Site.edge,Site.a,Site.evals,Site.t,Site.v,site,ofInput,alignUp]
  omega

theorem site_rotation : (site q a cs k b).s.rotation.natAbs = a+1 := by
  change (-((a : Int)+1)).natAbs = _
  omega

theorem site_instances : (site q a cs k b).n = q.instances := rfl

theorem Site.weights_fit (hz : z.Fits) (hk : k < 64)
    (hn : z.n < 2^31) (hm : 2 ≤ z.s.rotation.natAbs) (hm' : z.s.rotation.natAbs ≤ 2^31)
    (he : z.edge < 2^210) : Weights.Fits (z.weights k) := by
  have h1 := z.v_le
  have h2 := z.edge_low
  have h3 := z.edge_high
  have h4 := hz.abi
  unfold cap at h4
  constructor
  · exact hk
  · exact hn
  · exact hm
  · change z.v + 224 ≤ selBase z.s z.a
    omega
  · change z.t + 160 + 32 ≤ selBase z.s z.a
    omega
  · exact h4
  · change 32 ≤ selBase z.s z.a
    omega
  · exact scratch_space _ _ _
  · simp only [Weights.Config.limit,Weights.Config.stop,Weights.Config.count,Weights.nodeCount,
      Site.weights,lagBase,selBase,alignUp]
    unfold Site.edge at he
    omega
  · change z.t + 832 + 192 ≤ selBase z.s z.a
    omega

theorem Planned.blind (h : Planned q a cs k cfg b) : q.key.cs.blindingFactors = .ok a :=
  (blindCount_iff ..).mp h.initial.dimensions.blind.1

theorem Planned.weights_fit (h : Planned q a cs k cfg b)
    (hd : q.Denotes t gi) (hb : Decider.Plan gi t.mode b) :
    Weights.Fits ((site q a cs k b).weights (renderOf gi b.base.output).pv.k) := by
  apply Site.weights_fit h.fit _ h.initial.key.instances _ _ h.edge_cap
  · rw [show (renderOf gi b.base.output).pv.k = gi.vk.domain.k from hb.env.domainN.2.symm,
      hd.fields.1]
    exact h.initial.key.bound.1
  · have hh := Certified.blindingFactors_ge_six h.blind
    rw [site_rotation]
    omega
  · have hh := h.initial.dimensions.blind.2
    rw [site_rotation]
    omega

theorem Origin.outputs {l : Vm.Plan} (o : Origin z l cfg) : Weights.Outputs l.memory := by
  have d := o.addresses
  simp only [Weights.Outputs,d.xN,d.xNMinus1Inv,d.lLast,d.lBlind,d.l0,d.instanceEval,pn_offset]
  repeat' constructor

#assert_axioms Planned.weights_fit [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
