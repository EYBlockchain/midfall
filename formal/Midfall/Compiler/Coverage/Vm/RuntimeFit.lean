import Midfall.Compiler.Coverage.Vm.RuntimeFull
import Midfall.Compiler.Coverage.Vm.Surface
import Midfall.Compiler.Coverage.Vm.Span
import Midfall.Compiler.Coverage.Vm.Shadow

/-! The exact relative addressing and stream labels accepted by the machine follow from packet placement and the native query list. -/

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

theorem operand_list (hi : Initial v n b cs)
    (hm : l.meta_ = (schedule v b cs).metadata.setNumPointSets k)
    (he : Evidence v (Vm.frame (Arithmetic.relative l)) rows parts)
    (ha : Addressed (Arithmetic.relative l) B rows) :
    ∀ r ∈ rows, Interpret.Operands l B (Vm.frame (Arithmetic.relative l)) r.2 := by
  intro r hr u hu
  have hh := he.emitted.reads _ hr _ hu
  have hw := (ha r hr u hu).2.2
  have hd := he.ready
  rw [relative_frame hi hm] at hd hw
  change Interpret.Operand l B u _
  rw [relative_frame hi hm]
  rcases index hi hh with ⟨j,hj⟩ | rfl
  · have hb := hj.bound.trans hi.evals
    have hg := allocation hd hh (relative_lookup hj ..)
    rw [hg,Vk.Relative.physical_address _ hb] at hw
    rw [hg]
    exact .theta _ (Vk.Relative.width hb).1 hw
  · have hg := allocation hd hh (public_lookup ..)
    rw [hg,public_address] at hw
    rw [hg]
    exact .instance_ hw

theorem covered (he : Evidence v f rows parts)
    (hs : l.sortedSimple = parts.sortedSimple) (B : Bindings) (O : Output) :
    Covered l (nativeRows B.input rows O) := by
  intro x hx k hk
  rcases List.mem_append.mp hx with hx | hx
  case inr =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    contradiction
  obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hx
  have hu : e.1 ∈ rows.map Prod.fst := List.mem_map_of_mem hm
  rw [← he.linked.labels,Selector.names] at hu
  obtain ⟨idn,_,hu⟩ := List.mem_map.mp hu
  change k ∈ e.1.toList at hk
  rw [← hu,Function.comp_apply,Selector.name] at hk
  rw [hs]
  cases hl : Selector.slot idn <;> rw [hl] at hk
  case none => contradiction
  case some j =>
    have hv : parts.sortedSimple[j]? = some k := by simpa using hk
    exact List.mem_iff_getElem?.mpr ⟨j,hv⟩

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.operand_list [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.covered [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
