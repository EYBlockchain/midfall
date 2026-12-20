import Midfall.Compiler.Coverage.Flow.WeightLimits
import Midfall.Compiler.Middle.Layout
import Midfall.Compiler.Decider.Read

/-! All live transcript intervals survive interpolation and quotient evaluation. -/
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

open Vm.Execution (resultSlot mainSlot)

variable {vk : Key} {pv : PlanView} {l : Vm.Plan} {o : CertOut} {p n : Nat}

/-- Every live interval lies in the planned allocation outside the seven
scalar outputs and the linearization workspace. -/
def Zone (z : Site) (p n : Nat) : Prop :=
  z.v ≤ p ∧ p+n ≤ z.edge ∧ (p+n ≤ z.t+832 ∨ z.t+1120 ≤ p)

theorem Zone.free (h : Zone z p n) (k : Nat) : (z.weights k).free p n := by
  have := z.edge_high
  simp only [Weights.Config.free,Site.weights]
  unfold Zone at h
  exact ⟨by omega,Or.inl (by omega)⟩

theorem Zone.safe (h : Zone z p n) (ho : Origin z o.out.plan cfg)
    (hr : Middle.returnEnd o ≤ z.v) (k : Nat) :
    Middle.Safe o (z.weights k) p n := by
  have d := ho.addresses
  have hs := ho.scratch
  have h1 := z.edge_high
  have h2 := temp_bound z.s z.a
  have h3 := stack_bound z.s z.a cfg.quotientStateWords
  right
  refine ⟨h.free k,?_⟩
  simp only [resultSlot,mainSlot,Source.quotientSlot,d.quotientEval,d.quotient,hs.selector,
    hs.temp,hs.stack,pn_offset,show ∀ t, LoweringV3.cAddr (Layout.atOffset t) = t from pn_offset]
  unfold Zone at h
  omega

theorem Origin.protected (ho : Origin z l cfg) (sh : Shape vk z)
    (ht : Taken z pv) (hv : pv.vk = l.vk) : Weights.Protected vk l pv := by
  have d := ho.addresses
  have h1 := z.v_le
  have h2 := z.evals_le
  have h3 := z.edge_low
  intro x hx
  rw [ho.weights ht]
  apply Zone.free
  simp only [Weights.regions,hv,← ho.bytes,d.vk,d.theta,d.beta,d.gamma,d.trashChallenge,d.y,d.x,
    d.x1,d.x2,d.x3,d.x4,d.fCom,d.pi,d.qEvalCptr,d.g1Identity,d.reversedEvals,d.comms,pn_offset,
    sh.evals,Weights.commitments,sh.committed,List.mem_cons,List.not_mem_nil,or_false] at hx
  unfold Zone Site.edge
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega

theorem Origin.layout (ho : Origin z o.out.plan cfg) (sh : Shape vk z)
    (hr : Middle.returnEnd o ≤ z.v) (h31 : 31 ≤ o.out.plan.vk.constants.length) (k : Nat) :
    Middle.Layout vk o (z.weights k) := by
  have d := ho.addresses
  have h1 := z.v_le
  have h2 := z.evals_le
  have h3 := z.edge_low
  have h4 := z.count
  unfold helpers at h4
  refine ⟨h31,?_,?_⟩
  · intro x hx
    apply Zone.safe _ ho hr k
    simp only [Middle.regions,← ho.bytes,d.vk,d.x,d.x1,d.x2,d.x3,d.x4,d.fCom,d.pi,d.qEvalCptr,
      d.reversedEvals,d.lookupMComms,d.permZComms,d.lookupHelperComms,d.lookupZComms,
      d.trashcanComms,d.quotientLimbComms,pn_offset,sh.evals,sh.lookups,sh.perm,sh.groups,
      sh.trash,sh.quotient,List.mem_cons,List.not_mem_nil,or_false] at hx
    unfold Zone Site.edge
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega
  · intro j hj
    have hj' : j < z.s.adv := List.mem_range.mp (by rw [ho.metadata] at hj; exact hj)
    rw [d.adviceComms,pn_offset]
    apply Zone.safe _ ho hr k
    unfold Zone Site.edge
    omega

#assert_axioms Origin.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Origin.protected [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
