import Midfall.Compiler.Coverage.Flow.BindStream

/-! The bindings checker sees a permutation of exactly the scalar and evaluation addresses. -/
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


namespace Bind
variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig}


variable (δ : Fr r)

theorem fixed_slots (v : Key) (qs : List Weights.Query) :
    (qs.filterMap fun q => if v.cs.hasSimpleSelectorCol q.1.index then none
      else some (Direct.Slot.fixed q.1.index q.2.int)) =
      (qs.filter (Weights.ordinary v.cs)).map fun q => Direct.Slot.fixed q.1.index q.2.int := by
  induction qs with
  | nil => rfl
  | cons q qs ih => cases h : v.cs.hasSimpleSelectorCol q.1.index <;>
      simp [Weights.ordinary,h] at ih ⊢ <;> exact ih

theorem Seated.slot_images (h : Seated v n a cs k l) (s : Streams) :
    (querySlots v.cs).map (readAt s l δ).read =
      adviceRun (schedule v a cs) l ++ fixedRun (schedule v a cs) l ++
        (committedRun (schedule v a cs) l ++ [load (pn l.memory.instanceEvalMptr)]) := by
  have hc : committedRun (schedule v a cs) l = [term l.memory 0] := by
    rw [committedRun,h.init.key.committed]
    rfl
  have hi : v.cs.instanceQueries.toList.map (fun q => slotAt l Direct.Slot.instanceCol
      (columnSite q)) = [term l.memory 0,load (pn l.memory.instanceEvalMptr)] := by
    change v.cs.instanceQueries.toList.map (slotAt l Direct.Slot.instanceCol ∘ columnSite) = _
    rw [← List.map_map,h.init.key.queries.inputs,List.map_cons,List.map_cons,List.map_nil,
      h.committed,h.public]
  simp only [querySlots,fixed_slots,h.init.key.domain.wf.singlePhase,List.range_zero,
    List.map_nil,List.append_nil,List.map_append,List.map_map,adviceRun,fixedRun,hc]
  rw [← h.advice,← h.fixed,← show [term l.memory 0,load (pn l.memory.instanceEvalMptr)] =
      [term l.memory 0] ++ [load (pn l.memory.instanceEvalMptr)] from rfl,← hi]
  rfl

theorem reorder {α : Type} (a b c d e : List α) (x : α) :
    (a ++ (b ++ c ++ (d ++ [x])) ++ e).Perm (x :: (a ++ (d ++ b ++ c ++ e))) := by
  have h : (b ++ c ++ d).Perm (d ++ b ++ c) := by
    rw [List.append_assoc d]
    exact List.perm_append_comm
  simp only [← List.append_assoc]
  rw [List.append_assoc _ [x] e,List.singleton_append]
  apply List.perm_middle.trans
  apply List.Perm.cons
  apply List.Perm.append_right
  simpa only [List.append_assoc] using h.append_left a

theorem Seated.cells (h : Seated v n a cs k l)
    (he : NativeSchedule.evalCount v = (schedule v a cs).evals.length) :
    ((readAt (schedule v a cs) l δ).cells v.cs).Perm
      ((Weights.sourcePointers v l).map load) := by
  rw [Inputs.cells,h.slot_images,Weights.sourcePointers,List.map_cons,List.map_append,
    spill_terms,he,← flatten δ]
  exact reorder _ _ _ _ _ _

def addressOf (x : Vm.Term) := (Direct.Structured.address x).getD 0

theorem ordered {xs : List Vm.Term} {ps : List Nat} (h : xs.Perm (ps.map load)) :
    (xs.map addressOf).Perm ps := by
  have he : addressOf ∘ load = id := rfl
  simpa only [List.map_map,he,List.map_id] using h.map addressOf

theorem addressed {xs : List Vm.Term} {ps : List Nat} (h : xs.Perm (ps.map load)) :
    xs.mapM Direct.Structured.address = some (xs.map addressOf) := by
  have hall : ∀ x ∈ xs, Direct.Structured.address x = some (addressOf x) := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (h.mem_iff.mp hx)
    rfl
  clear h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.map_cons,hall x (List.mem_cons_self ..),
      ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))]
    rfl

#assert_axioms Seated.cells [propext, Classical.choice, Quot.sound] native []
#assert_axioms addressed [propext, Classical.choice, Quot.sound] native []

end Bind

end Midfall.CheckedGenerator.Coverage.Flow
