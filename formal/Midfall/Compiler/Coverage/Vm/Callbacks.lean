import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Assembly
import Midfall.Compiler.Coverage.Pcs.NativeCounts
import Midfall.Compiler.Callback

/-! Instantiation of native algebra bindings on the physical VM frame, before any Solidity rendering. This proof uses only the native scalar count and memory layout. -/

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
  {r₀ : Release.Pinned.Request} {target : Codegen.Target}
  {r₁ : DeciderRequest.Input} {mode : Decider.Target}
  {jobs : List (List String)} {blocks : QuotientComputationBlocks} {out : CertOut}


open Direct.Structured (Bindings Output bindings)

theorem Executed.callback (he : Executed i.vk (schedule i.vk b cs) i.numInstances w t u pcs z l)
    (hi : Initial i.vk i.numInstances b cs)
    (h : Prepared i δ (schedule i.vk b cs) parts w) :
    ∃ B O, bindings i.vk δ l = some B ∧ Direct.Structured.compile i.vk B.input = .ok O ∧
      Direct.Structured.guardValid B O = true ∧
      Midfall.CheckedGenerator.Callback.qvm i.vk δ l =
        .ok (Midfall.CheckedGenerator.Callback.blocks l O) := by
  have ho := origin he.result
  have hf := Flow.fits_of hi (reserve hi h).2
    (show l.vk.len < 2^200 by rw [he.selected.key]; exact h.small hi.key)
  have hd : Flow.Bind.Seated i.vk i.numInstances b cs (Pcs.needed (schedule i.vk b cs)) l :=
    ⟨hi,Flow.Bind.located ho,ho.metadata,he.assigned⟩
  have hb := hd.binds δ (Pcs.native_scalars hi) ho hf
  obtain ⟨O,hc,hg⟩ := hd.compile δ (Pcs.native_scalars hi) ho hf
  exact ⟨_,O,hb,hc,hg,Midfall.CheckedGenerator.Callback.qvm_ok hb hc⟩

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.Executed.callback [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

