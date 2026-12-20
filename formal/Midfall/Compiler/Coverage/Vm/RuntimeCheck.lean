import Midfall.Compiler.Coverage.Vm.RuntimeMachine
import Midfall.Compiler.Coverage.Vm.RuntimePrefix
import Midfall.Compiler.Evaluator.Arithmetic

/-! The generated inline and external QVM computations pass their arithmetic checks. External evaluation also admits the prescribed replay. -/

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

open Midfall.LoweringV2 (constTableOf)
variable {fuel : Nat}

theorem Materialized.inline_ok (h : Materialized gi b cs out)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (ht : gi.flags.trace = false)
    (he : gi.flags.externalQuotient = false)
    (hc : Interpret.Constants out.out.plan (constTableOf out.out.model))
    (hb : bindings gi.vk gi.E.delta out.out.plan = some B)
    (ho : Direct.Structured.compile gi.vk B.input = .ok O)
    (hf : 1024 ≤ fuel) :
    Vm.Execution.check fuel gi.vk out B O = true := by
  have hfull := h
  obtain ⟨w,parts,u,pcs,z,jobs,h,_,_,hp,_,hs⟩ := h
  obtain ⟨_,hg,_⟩ := hs.system
  have hv := (hfull.certificate hi ht hp.selected.quotient hb ho).2 he
  obtain ⟨rows,ws,hr,hrun,ha,hw,hu,hq⟩ :=
    (simulate_ok (out := out) hp hi h hb ho hc hv hg.columns hf).good
  simp only [Vm.Execution.check,hp.selected.quotient,hr,hrun,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨prefix_safe _,ha⟩,hw⟩,hu⟩,hq⟩

theorem Materialized.external_ok (h : Materialized gi b cs out)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (ht : gi.flags.trace = false)
    (hz : out.out.plan.quotient = some z)
    (hc : Interpret.Constants out.out.plan (constTableOf (compactModel out z).out.model))
    (hb : bindings gi.vk gi.E.delta out.out.plan = some B)
    (ho : Direct.Structured.compile gi.vk B.input = .ok O)
    (hf : 1024 ≤ fuel) :
    Evaluator.checkMath fuel gi.vk out B O z = true ∧ External.Replayable out B z := by
  have hv := (h.certificate hi ht hz hb ho).1
  obtain ⟨w,parts,u,pcs,z',jobs,h,_,_,hp,_,hs⟩ := h
  obtain rfl := Option.some.inj (hz.symm.trans hp.selected.quotient)
  obtain ⟨_,hg,_⟩ := hs.system
  obtain ⟨rows,ws,hr,hrun,ha,hw,hu,hq⟩ :=
    (simulate_ok (out := compactModel out z) hp hi h hb ho hc hv hg.columns hf).good
  exact ⟨Evaluator.checkMath_iff.mpr ⟨rows,ws,hr,hrun,ha,hw,hu,hq⟩,
    replay_ok hp hi h hb ho hc hv hg.columns⟩

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.Materialized.inline_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Materialized.external_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
