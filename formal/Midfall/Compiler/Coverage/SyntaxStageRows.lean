import Midfall.Compiler.Coverage.SyntaxStageRoutines
import Midfall.Compiler.Coverage.SyntaxTraceScript

/-! Instantiate transcript and Lagrange memory proofs on the same lowered input. -/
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


theorem Assembly.loadedCell (h : Assembly q t gi b cs cfg B) :
    loadedKey B = payload (staging q gi b cs B).v (staging q gi b cs B).bytes := by
  rw [loadedKey,h.vk_start]
  rfl

theorem Assembly.rows (h : Assembly q t gi b cs cfg B) :
    (renderOf gi B.base.output).slice .transcriptParser =
      (staging q gi b cs B).code Flow.mismatch :=
  (h.planned.hits h.plan).slice (h.planned.taken h.denotes h.plan) rfl

theorem Assembly.rowsAccess (h : Assembly q t gi b cs cfg B)
    (hr : Ready key B whole) (hh : ongoing B xs heap) :
    Runs key boundary [hoist evm whole] xs heap
      ((renderOf gi B.base.output).slice .transcriptParser)
      (ongoing B) (Trace.budget (staging q gi b cs B).cost) := by
  rw [h.rows]
  unfold ongoing at hh ⊢
  rw [h.loadedCell] at hh ⊢
  exact Trace.script h.planned.fit (Trace.Book.of_check hr.parser) hh.1 hh.2

theorem Assembly.weightsAccess (h : Assembly q t gi b cs cfg B)
    (hr : Ready key B whole) (hh : ongoing B xs heap) :
    let R := renderOf gi B.base.output
    Runs key boundary [hoist evm whole] xs heap (Weights.closed R.consts R.pv)
      (ongoing B) (((staging q gi b cs B).weights R.pv.k).count+308) := by
  let R := renderOf gi B.base.output
  have hw : Weights.closed R.consts R.pv =
      ((staging q gi b cs B).weights R.pv.k).code R.consts :=
    (h.planned.hits h.plan).weights (h.planned.taken h.denotes h.plan)
  dsimp only
  rw [hw]
  unfold ongoing at hh ⊢
  rw [h.loadedCell] at hh ⊢
  exact Lagrange.permissions (Lagrange.site_valid (h.planned.weights_fit h.denotes h.plan))
    hr.batch hr.fails hh.2 hh.1

#assert_axioms Assembly.loadedCell [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.rows [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.rowsAccess [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.weightsAccess [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
