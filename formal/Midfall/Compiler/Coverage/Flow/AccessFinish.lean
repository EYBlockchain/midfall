import Midfall.Compiler.Coverage.Flow.AccessBatchRun

/-! Discharge the exact production verifier ending for either accumulator choice. -/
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

theorem Assembly.finishStops (h : Assembly q t gi b cs cfg B)
    (hf : Fails key [hoist evm whole])
    (hc : Decider.Routine.finalCheck B.base.output.out.plan whole = true)
    (hs : "success" ∈ keys xs) (hr : "r" ∈ keys xs) (heap : Heap) :
    Runs key boundary [hoist evm whole] xs heap
      ((renderOf gi B.base.output).slice .finalPairing ++
        (renderOf gi B.base.output).slice .traceReturn) Stops 84 := by
  let R := renderOf gi B.base.output
  have hp := h.planned
  have hb := h.plan
  have hx := hp.hits hb
  have hw := ClosingAccess.allocated hp.origin hp.edge_cap
  have hh := Ending.batch_terms hp.origin rfl hb.constants hb.positions.1
    (Syntax.assembly (Flow.built hb.lowered)).template hx
  have hc' : ClosingAccess.Checked [hoist evm whole] (Final.layout B.base.output.out.plan) :=
    Resolves.checked hc
  change Runs _ _ _ _ _ (R.slice .finalPairing ++ R.slice .traceReturn) _ _
  rw [Final.finish_eq (R := R) hh.last]
  cases ha : gi.cfg.accumulator with
  | none =>
    rw [Final.pairing_eq (R := R) hh.last ha]
    exact ClosingAccess.plain hw.pair hf hc' hs (by decide)
  | some acc =>
    have hv : R.pv.hasAccumulator = true := by
      change gi.cfg.accumulator.isSome = true
      rw [ha]; rfl
    have he : R.slice .finalPairing = Batch.program (Batch.layout B.base.output.out.plan) := by
      change Inline.inlineContractConstants (constTableOf B.base.output.out.model)
        (emitFinalPairingArms R.pv.hasAccumulator
          B.base.output.out.plan.memory.accumulatorPairingBatchMptr) = _
      rw [hv,Ending.batch_inlined hh]
    rw [he]
    exact ClosingAccess.batched hw hf hc' hs hr le_rfl

theorem Assembly.finishAccess (h : Assembly q t gi b cs cfg B)
    (hf : Fails key [hoist evm whole])
    (hc : Decider.Routine.finalCheck B.base.output.out.plan whole = true)
    (hs : "success" ∈ keys xs) (hr : "r" ∈ keys xs) (heap : Heap) :
    Runs key boundary [hoist evm whole] xs heap
      ((renderOf gi B.base.output).slice .finalPairing ++
        (renderOf gi B.base.output).slice .traceReturn) (fun _ _ => True) 1600000 :=
  (h.finishStops hf hc hs hr heap).weaken (fun _ _ _ => trivial) (by decide)

#assert_axioms Assembly.finishStops [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.finishAccess [propext, Classical.choice, Quot.sound] native []
end

end Midfall.CheckedGenerator.Coverage
