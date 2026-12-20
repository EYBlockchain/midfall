import Midfall.Compiler.Coverage.Ending.Decode
import Midfall.Compiler.Coverage.Ending.Batch

/-! Validate both the emitted accumulator helper declarations and the call site, including RHS MSM gas. -/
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

namespace Ending

open Midfall.Generator.PlanNew (pn)
open Flow (Origin pn_offset offset_add Hits get_shared Upper Planned site)
open Solidity (Parameters Artifact Bundle)
variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}
  {o : CertOut} {ar : Solidity.Artifact} {pv : PlanView} {m : Model}
  {B : Bundle} {k b : Nat} {cs : Array Nat}

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {tab : Source.Table}

theorem gas_amount (hb : Flow.Built gi o) (he : gi.cfg.accumulator.isSome = true)
    (hc : Parameters pv o.out.model ar.extra) (hn : o.out.model.accFixedBases = []) :
    (constTableOf o.out.model).lookup "ACC_RHS_MSM_GAS" = some 12000 := by
  have ha := (Syntax.assembly hb).acc
  have h : o.out.model.expectedHasAccumulator = true := by
    rw [ha,accExpectationsOf]
    change (match gi.cfg.accumulator with
      | none => (false,0,0,0,false)
      | some e => (true,e.offset,e.numLimbs,e.numLimbBits,e.hasCarriedScalars)).1 = true
    cases g : gi.cfg.accumulator <;> simp [g] at he ⊢
  have hv := (Syntax.assembly hb).rhs
  rw [h,hn] at hv
  have hgas : o.out.model.accRhsMsmGas = 12000 := (Except.ok.inj hv.symm)
  apply hc.lookup
  simp only [LoweringV3.expectedConsts,h,hgas,ite_true,List.lookup_append]
  split <;> split <;> kernel_rfl

theorem guard_check (ho : Origin z l cfg) (hf : Accumulator.Layout l i) (hp : BatchPins l tab)
    (hh : Hits z tab) (hg : tab.lookup "ACC_RHS_MSM_GAS" = some 12000) :
    Accumulator.check l i tab = true := by
  have ha : tab.lookup "INSTANCE_CPTR" = some (Accumulator.first l) := by
    rw [Accumulator.first,ho.offsets,z.stop_eq]
    exact hh.ins
  have hv := validate_inline hp ha hg i
  have he : Inline.inlineContractConstants tab (Accumulator.rawHelpers l i) =
      Accumulator.helpers l i := by
    apply Flow.Closing.result
    apply Flow.Closing.append _ _ hh.keys
    · exact ⟨by kernel_rfl,helpers_inline hh⟩
    · exact ⟨by kernel_rfl,hv⟩
  simp only [Accumulator.check,decide_eq_true hf,he,guard_inline hh,Parity.body_self,Bool.true_and]

end Ending


#assert_axioms Ending.gas_amount [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ending.guard_check [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
