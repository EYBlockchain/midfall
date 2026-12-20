import Midfall.Compiler.Coverage.Vm.Arity

/-! Positive, bounded chunks for each structured lookup. The extracted rows are always contained in the original circuit and retain the native column order. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Callback

open Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {v : Key} {n b k : Nat} {cs : Array Nat}
  {l : LogupBatchedArgument FrR} {chunk : LogupChunkedArgument FrR}
  {ev : Evaluator FrR} {a : ConstraintSystemMeta} {d : Data} {δ : FrR}


structure Slice {α : Type} (input xs : Array α) : Prop where
  positive : 0 < xs.size
  bound : xs.size ≤ input.size
  rows : xs.toList ⊆ input.toList

theorem groups {α : Type} (fuel : Nat) (h : 0 < k) (input xs : Array α)
    (acc : Array (Array α)) (hb : xs.size ≤ input.size) (hs : xs.toList ⊆ input.toList)
    (ha : ∀ g ∈ acc.toList, Slice input g) :
    ∀ g ∈ (rustChunks.go fuel k xs acc).toList, Slice input g := by
  induction fuel generalizing xs acc with
  | zero => exact ha
  | succ fuel ih =>
    rw [rustChunks.go]
    split
    · exact ha
    rename_i hx
    apply ih
    · rw [Array.drop,Array.size_extract]
      omega
    · rw [Array.drop,Array.toList_extract,List.extract]
      exact fun _ h => hs (List.mem_of_mem_drop (List.mem_of_mem_take h))
    · rw [Array.toList_push,List.forall_mem_append,List.forall_mem_singleton]
      refine ⟨ha,?_,?_,?_⟩
      · rw [Array.take,Array.size_extract]; omega
      · rw [Array.take,Array.size_extract]; omega
      · rw [Array.take,Array.toList_extract,List.extract]
        exact fun _ h => hs (List.mem_of_mem_drop (List.mem_of_mem_take h))

structure Chunked (l : LogupBatchedArgument FrR) (chunk : LogupChunkedArgument FrR) : Prop where
  table : chunk.tableExpressions = l.tableExpressions
  selector : chunk.selector = l.selector
  groups : ∀ g ∈ chunk.inputExpressionChunks.toList, Slice l.inputExpressions g
  width : ∀ g ∈ chunk.inputExpressionChunks.toList, 0 < g.size ∧ g.size ≤ 32
  same : ∀ g ∈ chunk.inputExpressionChunks.toList,
    ∀ row ∈ g.toList, row.size = l.tableExpressions.size

theorem chunked (h : Initial v n b cs) (hl : l ∈ v.cs.lookups.toList) :
    ∃ chunk, l.chunkByDegree v.csDegree = .ok chunk ∧ Chunked l chunk := by
  obtain ⟨nb,hn,hpos⟩ := LoweringV3.TranscriptRows.nbParallelLookupsPerChunk_ok_of_wf
    h.key.domain.wf hl
  let xs := l.inputExpressions
  have hg := groups (xs.size / nb + 1) hpos xs xs #[] le_rfl
    (List.Subset.refl _) (by simp)
  have shape := h.dimensions.lookupShapes l hl
  rw [LogupBatchedArgument.chunkByDegree,hn]
  simp only [bind,Except.bind,rustChunks,ite_eq_right (Nat.ne_of_gt hpos),pure,Except.pure]
  refine ⟨_,rfl,rfl,rfl,hg,?_,?_⟩
  · intro g hm
    exact ⟨(hg g hm).positive,(hg g hm).bound.trans shape.2.1⟩
  · intro g hm row hr
    exact shape.2.2.2.2 row ((hg g hm).rows hr)

end Callback

end Qvm

#assert_axioms Qvm.Callback.groups [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.chunked [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

