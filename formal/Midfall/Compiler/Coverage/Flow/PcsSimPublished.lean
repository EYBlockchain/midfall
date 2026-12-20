import Midfall.Compiler.Coverage.Flow.PcsSimConstants
import Midfall.Compiler.Coverage.Pcs.Emit

/-! Identify the symbolic code with the production slice and the independently printed PCS rows. -/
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

variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}

theorem Assembly.pcsEmitted (h : Assembly q t gi b cs cfg B)
    (hp : Pcs.Planned B.base.output.out.plan.meta_ B.base.output.out.plan.data out bs) :
    emitPcsFromPlan (viewOf gi B.base) =
      [.block ((Flow.PcsSim.code B.base.output.out.plan out bs).map YulSemantics.Stmt.block)] := by
  let pv := viewOf gi B.base
  have ht : pv.truncatedChallenges = true :=
    (Flow.taken h.frame.origin (Flow.built h.plan.lowered) rfl).truncated
  have hx : GenAstPcs.computationsAst pv.meta_ pv.dat pv.memory pv.truncatedChallenges false =
      .ok (Flow.PcsSim.code B.base.output.out.plan out bs) := by
    rw [ht]
    exact Flow.PcsCode.generated hp h.frame.columns _ true
  change emitPcsFromPlan pv = _
  rw [emitPcsFromPlan,hx]
  rfl

theorem Assembly.pcsSlice (h : Assembly q t gi b cs cfg B)
    (hp : Pcs.Planned B.base.output.out.plan.meta_ B.base.output.out.plan.data out bs) :
    (renderOf gi B.base.output).slice .pcs =
      Flow.PcsSim.body (constTableOf B.base.output.out.model) B.base.output.out.plan out bs := by
  change Inline.inlineContractConstants (constTableOf B.base.output.out.model)
    (emitPcsFromPlan (viewOf gi B.base)) = _
  rw [h.pcsEmitted hp]
  rfl

theorem Assembly.pcsText (h : Assembly q t gi b cs cfg B)
    (hs : Payload.Sites gi.vk b cs)
    (hp : Pcs.Planned B.base.output.out.plan.meta_ B.base.output.out.plan.data out bs) :
    Syntax.Pcs.Gives B.base.output.out.model.pcsComputations (viewOf gi B.base) := by
  let pv := viewOf gi B.base
  have hb := Flow.built h.plan.lowered
  have ht : pv.truncatedChallenges = true := (Flow.taken h.frame.origin hb rfl).truncated
  have hx : gi.flags.trace = false := h.accepted.shape.production.1
  have ha := (Syntax.assembly hb).pcs
  rw [hx] at ha
  have he : computations pv.meta_ pv.dat pv.memory pv.truncatedChallenges false =
      .ok B.base.output.out.model.pcsComputations := by
    rw [ht]
    exact ha
  have hr : Flow.PcsText.Ready pv.meta_ pv.dat pv.memory out bs := (h.pcsSpecs hs).ready hp
  rw [Except.ok.inj (he.symm.trans (Pcs.Render.total hr.planned hr.inputs.cols _ _))]
  exact hr.gives (pv := pv)

#assert_axioms Assembly.pcsEmitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.pcsSlice [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.pcsText [propext, Classical.choice, Quot.sound] native []
end

end Midfall.CheckedGenerator.Coverage
