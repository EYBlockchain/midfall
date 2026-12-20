import Midfall.Compiler.Coverage.Flow.AccessLinearBody

/-! The generated linearization uses reserved addresses for its two output words in every mode. -/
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

variable {key : Option (List UInt8)} {fs : Funs} {whole : Source.Body} {xs : Vars}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}

open Midfall.Generator.PlanNew (pn)
open ClosingAccess (Window)

theorem ClosingAccess.linSites (z : Flow.Site) (hu : z.edge < 2^210) :
    Window (z.t+160) 32 ∧ Window (z.t+1056) 64 := by
  have hv := z.v_le
  have he := z.edge_low
  have hl := Ending.low z
  unfold Window boundary
  omega

theorem ClosingAccess.linAddress {pv : PlanView} {model : Model} {extra : Source.Table}
    (hc : Solidity.Parameters pv model extra) :
    (constTableOf model).lookup "QUOTIENT_MPTR" = some (pn pv.memory.quotientMptr) :=
  Flow.get_shared hc (by decide +kernel) (by kernel_rfl)

theorem Assembly.linearAccessSmall (h : Assembly q t gi b cs cfg B)
    (hr : "r" ∈ keys xs) (heap : Heap) :
    Runs key boundary fs xs heap (Solidity.linearPart gi B.base) (Same xs) 132 := by
  let z := Flow.site q b cs (Pcs.needed (schedule gi.vk b cs)) B
  have hp := h.planned
  have hx := hp.hits h.plan
  have hw := ClosingAccess.linSites z hp.edge_cap
  have hn : (viewOf gi B.base).k < 64 := by
    rw [← h.plan.env.domainN.2]
    exact h.accepted.shape.k
  have hd : (constTableOf B.base.output.out.model).lookup "QUOTIENT_MPTR" =
      some (pn B.base.output.out.plan.memory.quotientMptr) :=
    ClosingAccess.linAddress h.plan.constants
  rw [hp.origin.addresses.quotient,Flow.pn_offset] at hd
  change Runs _ _ _ _ _ (Inline.inlineContractConstants (constTableOf B.base.output.out.model)
    (emitQuotientLinAt (viewOf gi B.base).k)) _ _
  rw [Linear.specialize _ _ _ _ hx.x hd (hx.keys.none (by kernel_rfl))]
  exact (ClosingAccess.linear hw.1 hw.2 hr hn).one (by decide)

theorem Assembly.linearAccess (h : Assembly q t gi b cs cfg B)
    (hr : "r" ∈ keys xs) (heap : Heap) :
    Runs key boundary fs xs heap (Solidity.linearPart gi B.base) (Same xs) 1600000 :=
  (h.linearAccessSmall hr heap).cost (by decide)

#assert_axioms ClosingAccess.linSites [propext, Classical.choice, Quot.sound] native []
#assert_axioms ClosingAccess.linAddress [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.linearAccessSmall [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.linearAccess [propext, Classical.choice, Quot.sound] native []
end

end Midfall.CheckedGenerator.Coverage
