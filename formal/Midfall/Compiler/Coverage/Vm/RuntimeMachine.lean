import Midfall.Compiler.Coverage.Vm.RuntimeLink

/-! A verified execution can be obtained for the same statement stream in both the exact and the guarded memory model. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Emit

open Midfall.CheckedGenerator.Arithmetic (labels arrange plan build compile values emit stack packet program constants peak)
open Midfall.CheckedGenerator.Coverage.Qvm.Trace (package foldPlan Sizes Counts Linked)

namespace Check

open Midfall.Generator.QuotientValidator

variable {v : Key} {f : Vm.Frame} {rows : Gates}
  {parts : QuotientIdentityParts} {q : QuotientProgramPlan} {z : PlannedQuotient}
  {x y : Halo2VerifyingKey} {p : Ptr} {m memory : VerifierMemoryLayout} {dat : Data}
  {model : QuotientOperandModel} {a : ConstraintSystemMeta}
  {n j k b : Nat} {cs : Array Nat} {δ : FrR}
variable {i : Vk.Inputs} {a' : QuotientProgramBuild} {w : Arithmetic.Candidate}

open Midfall.Instances Midfall.Generator.Certified Midfall.Yul
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold
variable {proof : ProofCalldataLayout} {pcs : PcsMemoryRequirements}
  {l : Vm.Plan} {prog : QuotientProgram} {ptr : Nat} {slots : QuotientStateSlots}


variable {s : Streams} {t u : Nat} {enc : Option Midfall.Generator.AccumulatorEncoding}


variable {gi : DeciderRequest.Model} {fp : H256}
  {jobs : List (List String)} {blocks : QuotientComputationBlocks} {out : CertOut}

open Direct.Structured (Bindings Output bindings)
variable {B : Bindings} {O : Output}

open Interpret (Script Contents Region Access Board Host Complete)
open Vm.Execution (Addressed Covered nativeRows)
open Midfall.Generator (partialCtxOfVerifier)
open Evaluator (compactModel)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

open Vm.Execution (Context Cells allowance simulate windows inputFields usePow program)
open Midfall.LoweringV2 (constTableOf)
variable {fuel : Nat}

theorem allowance_le (hf : 1024 ≤ fuel) (out : CertOut) (z : PlannedQuotient) :
    z.program.len+1024 ≤ allowance fuel out z := by
  unfold allowance
  omega

structure Evaluated (gi : DeciderRequest.Model) (out : CertOut)
    (B : Bindings) (O : Output) (z : PlannedQuotient) (fuel : Nat) : Prop where
  good : ∃ rows ws, Direct.compileGates gi.vk.cs gi.vk.cs.gates.toList = some rows ∧
    simulate fuel out B z = some ws ∧
    Addressed (Arithmetic.packetPlan gi.vk out.out.plan) B rows ∧
    Vm.Execution.Safe out.out.plan B ws ∧ Covered out.out.plan (nativeRows B.input rows O) ∧
    Vm.Execution.checkResults out.out.plan (nativeRows B.input rows O) ws = true

theorem simulate_ok
    (he : Done gi b cs w u pcs z out.out.plan)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (h : CandidateFor gi b cs w parts)
    (hb : bindings gi.vk gi.E.delta out.out.plan = some B)
    (ho : Direct.Structured.compile gi.vk B.input = .ok O)
    (hc : Interpret.Constants out.out.plan (constTableOf out.out.model))
    (hv : Syntax.Qvm.Certificate (view out) z.program (Syntax.Qvm.replies out.out.plan O))
    (hl : out.out.model.simpleSelectorCols = out.out.plan.sortedSimple)
    (hf : 1024 ≤ fuel) :
    Evaluated gi out B O z fuel := by
  have ha := Interpret.actual (he.storage hi h hb) (region h he.selected) (usePow out)
  obtain ⟨rows,ws,hr,hu,hw,hs,hq,hx⟩ := Executed.run he hi h hb ho ha hc (view out)
  rw [← Interpret.actual_body hc hv hl] at hx
  have run := hx _ (allowance_le hf out z)
  refine ⟨rows,ws,hr,?_,hu,hs,hw,hq⟩
  unfold simulate Vm.Execution.run
  rw [Interpret.real] at run
  dsimp only
  rw [run]

theorem replay_ok (he : Done gi b cs w u pcs z out.out.plan)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (h : CandidateFor gi b cs w parts)
    (hb : bindings gi.vk gi.E.delta out.out.plan = some B)
    (ho : Direct.Structured.compile gi.vk B.input = .ok O)
    (hc : Interpret.Constants out.out.plan (constTableOf (compactModel out z).out.model))
    (hv : Syntax.Qvm.Certificate (view (compactModel out z)) z.program
      (Syntax.Qvm.replies out.out.plan O))
    (hl : out.out.model.simpleSelectorCols = out.out.plan.sortedSimple) :
    External.Replayable out B z := by
  have ha := Interpret.replay (o := out) (he.storage hi h hb) (region h he.selected)
  obtain ⟨_,ws,_,_,_,hs,_,hx⟩ := Executed.run he hi h hb ho ha hc (view (compactModel out z))
  have hr := Interpret.actual_body (o := compactModel out z) hc hv hl
  change program (compactModel out z) = Interpret.body out.out.plan
    (view (compactModel out z)) z.program (Syntax.Qvm.replies out.out.plan O)
    (constTableOf (compactModel out z).out.model) at hr
  rw [← hr] at hx
  exact ⟨ws,hx _ (allowance_le le_rfl _ _),hs⟩

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.allowance_le [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.simulate_ok
 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.replay_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
