import Midfall.Compiler.Coverage.Ending.Pins

/-! The final slice with a carried proof expands to the complete checked pairing program. -/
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

open Inline (inlineScan inlineContractConstants inlineStmtStep boundOf inExpr)
open Flow (scan_cons scan_nil expr_var expr_op expr_call)
open Midfall.Lowering.GenAst
variable {tab : Source.Table}

theorem expr_lit (fuel : Nat) (n : Nat) (tab : Source.Table) (sh : List String) :
    inExpr fuel (ylit n) tab sh = ylit n := by cases fuel <;> rfl

theorem batch_inlined (h : BatchPins l tab) :
    inlineContractConstants tab
      (emitFinalPairingArms true l.memory.accumulatorPairingBatchMptr) =
      Batch.program (Batch.layout l) := by
  obtain ⟨h1,h2,_,_,_,h6,_⟩ := h.last
  simp (disch := decide +kernel) only [inlineContractConstants,Inline.inlineContractConstantsAt,
      emitFinalPairingArms,↓reduceIte,emitAccBatch,List.flatten_cons,List.flatten_nil,accMsmThenAdd,
      List.cons_append,List.nil_append,yset,yvar,yblock,
      ylet,yexpr,ycall,yop,yif,scan_cons,scan_nil,inlineStmtStep,expr_var,expr_op,
      expr_call,Option.map_some,List.map_cons,List.map_nil,h.digest,h.lhs,h.rhs,h.add,h.msm,h1,h2,h6,
      h.upper.none,expr_lit,boundOf,Flow.seek,List.append_nil]
  have tag : hexLiteral templateConstantsDefault.accumulator.pairingBatchDomainTagHex =
      accPairingBatchDomainTag.toNat := by
    rw [hexLiteral,hexVal,String.foldl_eq_foldl_toList,String.Slice.toString_eq,
      String.toList_copy_drop]
    decide +kernel
  rw [tag]
  rfl

theorem batch_check (hb : Final.check o = true) (hf : Batch.Fits (Batch.layout o.out.plan))
    (h : BatchPins o.out.plan (constTableOf o.out.model))
    (ha : (renderOf gi o).pv.hasAccumulator = true) :
    Batch.validate gi o = true := by
  have he : (renderOf gi o).slice .finalPairing = Batch.program (Batch.layout o.out.plan) := by
    change inlineContractConstants (constTableOf o.out.model)
      (emitFinalPairingArms (renderOf gi o).pv.hasAccumulator
        o.out.plan.memory.accumulatorPairingBatchMptr) = _
    rw [ha,batch_inlined h]
  change Batch.check o ((renderOf gi o).slice .finalPairing) = true
  simp only [Batch.check,hb,decide_eq_true hf,he,Parity.body_self,Bool.true_and]

end Ending


#assert_axioms Ending.expr_lit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ending.batch_inlined [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ending.batch_check [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
