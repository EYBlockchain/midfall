import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Candidate

/-! Rebuilding the symbolic frame after the VK is finalized preserves each addressed gate row. This justifies the execution checker’s use of the final key and actual memory when it selects a packet plan. -/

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

variable {v : Key} {f : Vm.Frame} {s : Streams} {rows : Gates}
  {δ : FrR} {parts : QuotientIdentityParts} {q : QuotientProgramPlan}
  {a : ConstraintSystemMeta} {d : Data} {l : Vm.Plan} {z : PlannedQuotient}
  {k j n b : Nat} {cs : Array Nat} {x : Halo2VerifyingKey}
  {m : VerifierMemoryLayout}

variable {i : Vk.Inputs} {a' : QuotientProgramBuild} {w : Arithmetic.Candidate}

open Midfall.Instances Midfall.Generator.Certified Midfall.Yul
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold
variable {y : Halo2VerifyingKey} {m' : VerifierMemoryLayout}
  {B : Direct.Structured.Bindings}

open Midfall.CheckedGenerator.Direct.Structured (bindings)
open Midfall.CheckedGenerator.Vm.Execution (Addressed)
open Vk.Relative (Located)

theorem expr_congr {e : Direct.Expr FrR} {a b : Slot → QuotientMem}
    (h : ∀ u ∈ Vm.slots e, a u = b u) :
    Vm.toExpr a e = Vm.toExpr b e := by
  induction e with
  | constant | simpleSelector => rfl
  | slot u => exact congrArg _ (h _ List.mem_cons_self)
  | negated _ ih => rw [Vm.toExpr,Vm.toExpr,ih h]
  | sum _ _ ih jh | product _ _ ih jh =>
    rw [Vm.slots,List.forall_mem_append] at h
    rw [Vm.toExpr,Vm.toExpr,ih h.1,jh h.2]

theorem slots_stable (h : Initial v n b cs) (u : Slot) (hu : u ∈ querySlots v.cs) :
    Vm.alloc (input (schedule v b cs) x (Arithmetic.symbolic m) k) u =
      Vm.alloc (input (schedule v b cs) y (Arithmetic.symbolic m') j) u := by
  have hx := ready_relative h x m k
  have hy := ready_relative h y m' j
  rcases index h hu with ⟨i,hi⟩ | rfl
  · exact (allocation hx hu (relative_lookup hi ..)).trans
      (allocation hy hu (relative_lookup hi ..)).symm
  · exact (allocation hx hu (public_lookup ..)).trans (allocation hy hu (public_lookup ..)).symm

theorem moved (hi : Initial v n b cs)
    (h : Evidence v (input (schedule v b cs) x (Arithmetic.symbolic m) k) rows parts) :
    Evidence v (input (schedule v b cs) y (Arithmetic.symbolic m') j) rows parts := by
  have hr := ready_relative hi y m' j
  have he := stream_of_direct hi hr h.emitted.direct
  have hc := h.linked.counts
  have hy : Counts ((schedule v b cs).metadata.setNumPointSets j) parts :=
    ⟨hc.gates,hc.permutation,hc.lookup,hc.trash,hc.columns⟩
  refine ⟨he,hr,⟨h.linked.sizes,Trace.families hy,hy,h.linked.labels,?_,
    h.linked.rest⟩,exact_of hy⟩
  rw [h.linked.expressions,vmRows,vmRows]
  apply List.map_congr_left
  intro e hm
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hm
  exact expr_congr (fun u hu => slots_stable hi u (he.reads g hg _ hu))

theorem relative_frame (h : Initial v n b cs)
    (hm : l.meta_ = (schedule v b cs).metadata.setNumPointSets k) :
    Vm.frame (Arithmetic.relative l) =
      input (schedule v b cs) l.vk (Arithmetic.symbolic l.memory) k := by
  simp only [Vm.frame,Arithmetic.relative,hm,data_ok h,Except.toOption,Option.getD_some]
  rfl

theorem rebase (hi : Initial i.vk i.numInstances b cs)
    (hm : l.meta_ = (schedule i.vk b cs).metadata.setNumPointSets k)
    (h : Prepared i δ (schedule i.vk b cs) parts w) :
    ∃ rows, Evidence i.vk (Vm.frame (Arithmetic.relative l)) rows parts := by
  obtain ⟨rows,he⟩ := h.evidence
  rw [h.frame] at he
  rw [relative_frame hi hm]
  let m := VerifierMemoryLayout.new i.meta_ (Vk.base i) (ptrMemory (valueFromNat 0))
    verifierMemoryLayoutConfigDefault
  exact ⟨rows,moved (x := Vk.base i) (m := m) (k := 0) hi he⟩

end Emit

end Qvm

#assert_axioms Qvm.Emit.expr_congr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.slots_stable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.moved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.relative_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.rebase [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

