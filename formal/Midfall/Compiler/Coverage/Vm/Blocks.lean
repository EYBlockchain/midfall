import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.NewRel
import Midfall.Compiler.Coverage.Vm.Compact

/-! All compact VM family blocks are emitted successfully over the finalized memory and unmodified native circuit, with or without the trace switch. -/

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

theorem Executed.sources (he : Executed i.vk (schedule i.vk b cs) i.numInstances w t u pcs z l)
    (hi : Initial i.vk i.numInstances b cs) :
    Callback.Sources i.vk.cs l.meta_ l.data := by
  rw [he.assigned,he.result]
  exact Callback.sources hi w.key _ _

theorem Executed.blocks (he : Executed i.vk (schedule i.vk b cs) i.numInstances w t u pcs z l)
    (hi : Initial i.vk i.numInstances b cs)
    (h : Prepared i δ (schedule i.vk b cs) parts w)
    (trace : Bool) :
    ∃ blocks, compactBlocksOf (frFieldCtx δ) i.vk.cs l trace = .ok blocks := by
  have hq : l.vmQuotient = .ok z := by rw [LoweringPlan.vmQuotient,he.selected.quotient]
  obtain ⟨blocks,sites,hb⟩ := Callback.compact hi (he.sources hi) z.plan
    (by rw [he.selected.plan,h.plan]; rfl) (by rw [he.selected.plan,h.plan]; rfl)
    z.stackMptr z.stateSlots trace δ
  exact ⟨blocks,by rw [compactBlocksOf,after hq,after hb]; rfl⟩

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.Executed.sources [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Executed.blocks [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

