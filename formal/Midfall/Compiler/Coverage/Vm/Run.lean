import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Placement

/-! Complete execution of the physical VM planner. Sorted selector relocation is checked against independently recomputed physical identity parts. -/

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

theorem columns {out : QuotientIdentityParts}
    (h : Prepared i δ s parts w)
    (hp : Diagnostics.parts (frFieldCtx δ) i.vk.cs (metadata s) dat = .ok out) :
    w.plan.sortedSimple = out.sortedSimple := by
  obtain ⟨_,hrows⟩ := h.evidence
  have hc := hrows.linked.counts.columns
  rw [h.frame] at hc
  rw [h.plan,(Trace.counts hp).columns]
  exact hc

theorem after {α β : Type} {x : Except Fault α} {y : α}
    (h : x = .ok y) (k : α → Except Fault β) : (x >>= k) = k y := by rw [h]; rfl

theorem lowered_eq (h : Lowered w a dat p m model z) :
    (⟨w.plan,w.build,z.program,z.stackMptr,z.stateSlots⟩ : PlannedQuotient) = z := by
  rw [← h.plan,← h.build]

theorem run_plan {out : QuotientIdentityParts} (h : Lowered w a dat p
      (Spill.adjust m) model z)
    (ha : metaDataForStableStaticLayout Features.solidity (envOf (frFieldCtx δ) v.cs)
      s.metadata n w.key = .ok (p,a,dat,memory))
    (hpr : ProofCalldataLayout.fromProtocol a.protocol abiVerifyProofProofCptr
      a.numEvals a.numPointSets = .ok proof)
    (hs : nativeCallbackScratchWords (frFieldCtx δ) v.cs a dat w.plan = .ok u)
    (hr : memoryRequirements a dat = .ok pcs)
    (ht : accMsmTerms enc n = .ok t)
    (hm : memoryLayoutFor (envOf (frFieldCtx δ) v.cs) a n w.key p (config w t u pcs) = .ok m)
    (hv : (completed w a dat p (Spill.adjust m) z proof pcs).validateGeneratorInvariants =
      .ok (.ok ()))
    (hk : vkCarriesBuild w.key w.build = true)
    (hp : Diagnostics.parts (frFieldCtx δ) v.cs a dat = .ok out)
    (hc : w.plan.sortedSimple = out.sortedSimple) :
    Arithmetic.newRel w Features.solidity (frFieldCtx δ) v.cs s.metadata n enc w.key =
      .ok (completed w a dat p (Spill.adjust m) z proof pcs) := by
  unfold config at hm
  rw [Arithmetic.newRel,after ha]
  dsimp only
  rw [after hpr,after hs,after hr,after ht,after hm,after h.operands,after h.program]
  dsimp only
  rw [lowered_eq h]
  unfold completed at hv
  rw [hv]
  simp only [bind,Except.bind,pure,Except.pure,hk,ite_true]
  change Descriptor.parts (frFieldCtx δ) (labels v.cs) a dat = _ at hp
  rw [hp]
  simp only [← hc,ite_true]
  rfl

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.columns [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.lowered_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.run_plan [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
