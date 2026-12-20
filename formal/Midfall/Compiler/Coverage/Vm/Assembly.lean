import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.NewRel
import Midfall.Compiler.Coverage.Flow.PcsSource

/-! The completed VM plan has exactly the committed data and allocator origin required by the shared transcript and PCS assembly proofs. -/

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

theorem origin (h : l = finished s n w t u pcs z) :
    Flow.Origin ⟨s,abiVerifyProofProofCptr,Pcs.needed s,n,l.vk.len⟩ l (config w t u pcs) := by
  rw [h]
  apply Flow.Origin.mk
  · rfl
  · rfl
  · dsimp only [finished,completed,placed,offset,Flow.Site.v]
  · rfl

theorem Executed.assembly
    (he : Executed i.vk (schedule i.vk b cs) i.numInstances w t u pcs z l)
    (hi : Initial i.vk i.numInstances b cs)
    (h : Prepared i δ (schedule i.vk b cs) parts w)
    (hn : NativeSchedule.check i.vk l.proofLayout = true) :
    Flow.PcsProof.Frame i.vk i.numInstances b cs (Pcs.needed (schedule i.vk b cs))
      (config w t u pcs) l := by
  obtain ⟨hf,hp⟩ := keys hi h
  rw [← he.selected.key] at hf hp
  refine ⟨⟨hi,(reserve hi h).2,?_,?_,he.assigned,he.sorted,hn,?_⟩,hf,hp⟩
  · rw [he.selected.key]; exact h.small hi.key
  · exact origin he.result
  · rw [he.selected.key,h.key_ok.2.1.count]; omega

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.origin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Executed.assembly [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

