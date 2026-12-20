import Midfall.Compiler.Coverage.External.Select
import Midfall.Compiler.Coverage.Vm.Geometry

/-! Prove the copied frame limits, selector return length and live accumulator separation. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}

namespace External

open Midfall.Generator.PlanNew (pn)
open Flow (Origin pn_offset offset_add Hits get_shared Upper Planned)
open Solidity (Parameters Artifact Bundle)
variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}
  {o : CertOut} {ar : Solidity.Artifact} {pv : PlanView} {m : Model}
  {B : Bundle} {k b : Nat} {cs : Array Nat}

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open Midfall.Generator.QuotientFold
open Decider (Variant)
variable {ext : QuotientExternal} {pin : Evaluator.Pin} {a : PlannedQuotient} {v : Variant}

open Qvm.Artifact (wrapper)
open Vm.Execution (resultSlot vkBase ySlot)

structure Bounds (z : Flow.Site) (l : Vm.Plan) (ext : QuotientExternal) : Prop where
  start : ext.frameBase = z.v
  stop : ext.frameEnd = z.t + 7040 + 32*z.s.evals.length
  width : ext.outputLen = 64 + 32*l.sortedSimple.length
  magic : ext.magic = quotientExternalMagic

theorem bounds (ho : Origin z l cfg) (hp : pn l.vkMptr = z.v)
    (hf : ext = wrapper l) : Bounds z l ext := by
  have hv := z.v_le
  have h0 : l.meta_.numEvals = z.s.evals.length := by rw [ho.metadata]; rfl
  subst ext
  refine ⟨hp,?_,congrArg (64+·) ?_,rfl⟩
  · unfold QuotientExternal.frameEnd wrapper quotientExternalFrameFromBounds
    dsimp only
    rw [hp,ho.addresses.reversedEvals,pn_offset,h0,← ho.bytes,show Generator.wordBytes = 32 by rfl]
    omega
  · exact Nat.mul_comm _ _

theorem low_return (bo : Bounds z l ext) (hs : l.sortedSimple.length ≤ z.s.simple)
    (ho : Origin z l cfg) :
    l.memory.quotientReturnMptr + ext.outputLen ≤ z.v := by
  rw [ho.scratch.qreturn,bo.width,Flow.Site.v,WirePlan.top]
  omega

theorem ports (bo : Bounds z l ext) (ho : Origin z l cfg)
    (hs : l.sortedSimple.length ≤ z.s.simple) (hl : z.s.simple ≤ 128) (hu : z.edge < 2^210) :
    (Evaluator.ports l ext).Fits := by
  have h1 := z.evals_le
  have h2 := z.edge_high
  have h3 := z.v_le
  have h4 : z.a ≤ z.edge := by unfold Flow.Site.edge; omega
  have h5 : Flow.selBase z.s z.a ≤ z.edge + 32 := by
    unfold Flow.selBase Flow.Site.edge alignUp; omega
  refine ⟨?_,bo.width,?_,?_,?_,?_,?_,?_⟩
  · exact show 128 ≤ l.memory.quotientReturnMptr by rw [ho.scratch.qreturn]; decide
  · change l.memory.quotientReturnMptr + ext.outputLen ≤ ext.frameBase
    rw [bo.start]; exact low_return bo hs ho
  · change ext.frameEnd ≤ _
    rw [bo.stop]; omega
  · change ext.frameBase ≤ resultSlot l
    rw [bo.start,resultSlot,ho.addresses.quotientEval,pn_offset]; omega
  · change resultSlot l + 32 ≤ l.memory.selectorAccMptr
    rw [resultSlot,ho.addresses.quotientEval,pn_offset,ho.scratch.selector]; omega
  · change l.memory.selectorAccMptr + 32*l.sortedSimple.length ≤ _
    rw [ho.scratch.selector]; omega
  · change ext.magic < _
    rw [bo.magic]; decide

theorem placed {src : Bytes} (h : Decider.connection o (.pinned ext pin src))
    (hs : Solidity.Slots o) (bo : Bounds z o.out.plan ext)
    (ho : Origin z o.out.plan cfg) (hl : o.out.plan.sortedSimple.length ≤ z.s.simple) :
    Evaluator.Placed o ext := by
  have hr := low_return bo hl ho
  have h1 := z.v_le
  have h2 := z.edge_low
  have h3 := z.edge_high
  have ha := ho.addresses
  refine ⟨h.2.2.2.1,h.2.2.2.2,hs,?_,?_,?_⟩ <;>
    simp only [Source.xSlot,Source.quotientSlot,Evaluator.Kept,Accumulator.Away,Accumulator.lhs,
      Accumulator.rhs,resultSlot,ha.vk,ha.x,ha.quotient,ha.quotientEval,ha.accRhs,ha.accLhs,
      ho.scratch.selector,pn_offset,
      show ∀ i, LoweringV3.cAddr (Layout.atOffset i) = i from pn_offset] <;> omega

end External


#assert_axioms External.bounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.low_return [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.ports [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.placed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
