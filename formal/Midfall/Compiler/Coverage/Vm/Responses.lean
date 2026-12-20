import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Callbacks
import Midfall.Compiler.Coverage.Vm.Replies

/-! The completed VM plan satisfies every callback reader, guard, arity, scope and storage premise required for code-generation coverage. -/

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

variable {B : Bindings} {O : Output}

theorem Executed.storage (he : Executed i.vk (schedule i.vk b cs) i.numInstances w t u pcs z l)
    (hi : Initial i.vk i.numInstances b cs)
    (h : Prepared i δ (schedule i.vk b cs) parts w)
    (hb : bindings i.vk δ l = some B) :
    Writes.Storage l B (quotientStateWords w.plan.selectorFold) := by
  refine Writes.storage hi (origin he.result) he.assigned hb ?_ (reserve hi h).2 ?_
    ((state_bound h.bounds t u pcs).trans (by decide))
    ((stack_bound h.bounds he.bound t pcs).trans (by decide))
  · rw [he.sorted,sortedNats,List.length_mergeSort]
    exact hi.key.queries.selectors.symm
  · rw [he.selected.key]
    exact h.small hi.key

theorem Executed.suitable (he : Executed i.vk (schedule i.vk b cs) i.numInstances w t u pcs z l)
    (hi : Initial i.vk i.numInstances b cs)
    (hb : bindings i.vk δ l = some B)
    (hc : Direct.Structured.compile i.vk B.input = .ok O) :
    Writes.Suitable l B O :=
  Writes.suitable hi (by rw [he.result]; rfl) hb hc

theorem Executed.replies (he : Executed i.vk (schedule i.vk b cs) i.numInstances w t u pcs z l)
    (hi : Initial i.vk i.numInstances b cs)
    (h : Prepared i δ (schedule i.vk b cs) parts w)
    (hb : bindings i.vk δ l = some B)
    (hc : Direct.Structured.compile i.vk B.input = .ok O) :
    Syntax.Qvm.Valid (Syntax.Qvm.replies l O) ∧
    ∀ t ∈ O.guards, Writes.Shape 321 (Direct.Structured.asTree t) := by
  have ht := Executed.suitable he hi hb hc
  have hs := Executed.storage he hi h hb
  exact ⟨ht.replies hs (by rw [quotientStateWords,quotientFixedStateWords]; omega),
    ht.guards_ok hs⟩

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.Executed.storage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Executed.suitable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Executed.replies [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

