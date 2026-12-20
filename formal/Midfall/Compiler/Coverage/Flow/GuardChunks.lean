import Midfall.Compiler.Coverage.Flow.GuardReads

/-! Chunking preserves admission of every lookup expression in the circuit. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open PlanNew (pn)
open Vm (Term)
open Direct (Slot)
open Direct.Structured (Inputs Bindings querySlots queryLayout load image bindings Bound)
open Allocation (tables)


namespace Guards

open Direct.Structured
variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig} {B : Bindings} {I : Inputs} {δ : Fr r}


attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

def Row (v : Key) (es : Array (Expression (Fr r))) := ∀ e ∈ es.toList, Coverage.Term v.cs e

def Rows (v : Key) (x : Chunk) := ∀ es ∈ x.toList, Row v es

structure LookupGroup (v : Key) (x : LogupChunkedArgument (Fr r)) : Prop where
  selector : Coverage.Term v.cs x.selector
  table : Row v x.tableExpressions
  chunks : ∀ c ∈ x.inputExpressionChunks.toList, Rows v c

theorem rows_extract {x : Chunk} (hx : Rows v x) (i j : Nat) : Rows v (x.extract i j) := by
  intro es h
  rw [Array.toList_extract,List.extract_eq_take_drop] at h
  exact hx _ (List.mem_of_mem_drop (List.mem_of_mem_take h))

theorem chunks_go (fuel w : Nat) {x : Chunk} {acc : Array Chunk} (hx : Rows v x)
    (ha : ∀ c ∈ acc.toList, Rows v c) :
    ∀ c ∈ (rustChunks.go fuel w x acc).toList, Rows v c := by
  induction fuel generalizing x acc with
  | zero => exact ha
  | succ fuel ih =>
    rw [rustChunks.go]
    split
    · exact ha
    · refine ih (rows_extract hx w x.size) ?_
      intro c hc
      rw [Array.toList_push,List.mem_append,List.mem_singleton] at hc
      rcases hc with h | rfl
      · exact ha _ h
      · exact rows_extract hx 0 w

theorem chunk_groups (h : Circuit v n) :
    ∃ args, mapExceptArray (fun l => l.chunkByDegree v.csDegree) v.cs.lookups = .ok args ∧
      ∀ x ∈ args.toList, LookupGroup v x := by
  suffices ∀ x ∈ v.cs.lookups.toList, ∃ y, x.chunkByDegree v.csDegree = .ok y ∧ LookupGroup v y by
    obtain ⟨args,he,_,ha⟩ := map_total _ this
    exact ⟨args,he,ha⟩
  intro x hx
  have ht : ∀ e ∈ x.selector :: x.tableExpressions.toList ++
      x.inputExpressions.toList.flatMap Array.toList, Coverage.Term v.cs e := by
    intro e he
    exact h.terms _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨x,hx,he⟩)))
  have hr : Rows v x.inputExpressions := by
    intro es he e hm
    exact ht e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨es,he,hm⟩))
  obtain ⟨nb,hn,hpos⟩ := LoweringV3.TranscriptRows.nbParallelLookupsPerChunk_ok_of_wf
    h.domain.wf hx
  rw [LogupBatchedArgument.chunkByDegree,hn]
  simp only [bind,Except.bind,rustChunks,ite_eq_right (Nat.ne_of_gt hpos),pure,Except.pure]
  refine ⟨_,rfl,?_,?_,?_⟩
  · exact ht _ (List.mem_append_left _ List.mem_cons_self)
  · exact fun e he => ht _ (List.mem_append_left _ (List.mem_cons_of_mem _ he))
  · exact chunks_go _ _ hr (by simp)

theorem trash_nodes (h : Circuit v n) {x : TrashArgument (Fr r)} (hx : x ∈ v.cs.trashcans.toList) :
    Coverage.Term v.cs x.selector ∧ Row v x.constraintExpressions := by
  have ht : ∀ e ∈ x.selector :: x.constraintExpressions.toList, Coverage.Term v.cs e :=
    fun _ he => h.terms _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,he⟩))
  exact ⟨ht _ List.mem_cons_self,fun _ he => ht _ (List.mem_cons_of_mem _ he)⟩

#assert_axioms chunk_groups [propext, Classical.choice, Quot.sound] native []

end Guards

end Midfall.CheckedGenerator.Coverage.Flow
