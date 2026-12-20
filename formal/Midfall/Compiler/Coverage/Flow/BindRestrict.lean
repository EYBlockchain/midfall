import Midfall.Compiler.Coverage.Flow.BindQueries

/-! Selector and public-instance values are filled separately from transmitted evaluations. -/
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


open Weights (restrict committed ordinary atImage selectors SelectorCount PublicCount publicEntries)
variable (δ : Fr r)

theorem restrict_map (p : Weights.Query → Bool) (xs : List Weights.Query)
    (f : Weights.Query → Vm.Term) :
    restrict p xs (xs.map f) = (xs.filter p).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [Weights.restrict_cons,h,ih]

theorem instances (v : Key) (l : Vm.Plan) (s : Streams) :
    (atImage v.cs (readAt s l δ)).inst =
      v.cs.instanceQueries.toList.map (fun q => slotAt l Direct.Slot.instanceCol (columnSite q)) := by
  simp only [atImage,Inputs.queries,Direct.inputs,Array.toList_map]
  rfl

theorem restrict_instances (h : Seated v n a cs k l) (p : Nat × Int → Bool) :
    restrict (fun q => p (columnSite q)) v.cs.instanceQueries.toList
      (atImage v.cs (readAt s l δ)).inst =
    ([(0,0),(1,0)].filter p).map (slotAt l Direct.Slot.instanceCol) := by
  rw [instances,restrict_map,← h.init.key.queries.inputs,List.filter_map,List.map_map]
  rfl

theorem Seated.instance_eval (h : Seated v n a cs k l) :
    restrict Weights.committed v.cs.instanceQueries.toList
      (atImage v.cs (readAt s l δ)).inst =
      run (term l.memory) 0 (schedule v a cs).committed.length := by
  rw [h.init.key.committed]
  exact (restrict_instances δ h (fun x => decide (x.1<1))).trans (congrArg (fun x => [x]) h.committed)

theorem Seated.instance_public (h : Seated v n a cs k l) :
    publicEntries v.cs (atImage v.cs (readAt s l δ)) =
      List.replicate (PublicCount v.cs) (load (pn l.memory.instanceEvalMptr)) := by
  have hl : PublicCount v.cs = 1 := by
    have he := congrArg (fun xs => (xs.filter fun p => !(decide (p.1<1))).length)
      h.init.key.queries.inputs
    rw [List.filter_map,List.length_map] at he
    exact he
  rw [hl]
  exact (restrict_instances δ h (fun x => !(decide (x.1<1)))).trans
    (congrArg (fun x => [x]) h.public)

def fixedAt (v : Key) (l : Vm.Plan) (q : Weights.Query) : Vm.Term :=
  if v.cs.hasSimpleSelectorCol q.1.index then .lit 1 else slotAt l Direct.Slot.fixed (columnSite q)

theorem fixed_eq (v : Key) (l : Vm.Plan) (s : Streams) :
    (atImage v.cs (readAt s l δ)).fixed = v.cs.fixedQueries.toList.map (fixedAt v l) := by
  simp only [atImage,Inputs.queries,Direct.inputs,Array.toList_map]
  rfl

theorem Seated.fixed_eval (h : Seated v n a cs k l) :
    restrict (Weights.ordinary v.cs) v.cs.fixedQueries.toList
      (atImage v.cs (readAt s l δ)).fixed =
      run (term l.memory) ((schedule v a cs).committed.length+(schedule v a cs).adviceQ.length)
        (schedule v a cs).ordinary.length := by
  rw [fixed_eq,restrict_map,← h.fixed]
  apply List.map_congr_left
  intro q hq
  have he : v.cs.hasSimpleSelectorCol q.1.index = false := by
    simpa only [Weights.ordinary,Bool.not_eq_true'] using (List.mem_filter.mp hq).2
  simp only [fixedAt,he,Bool.false_eq_true,↓reduceIte]

theorem selector_terms (v : Key) (l : Vm.Plan) (s : Streams) :
    selectors v.cs (atImage v.cs (readAt s l δ)) =
      List.replicate (SelectorCount v.cs) (.lit 1) := by
  rw [selectors,fixed_eq,restrict_map,SelectorCount,← List.map_const']
  apply List.map_congr_left
  intro q hq
  have he : v.cs.hasSimpleSelectorCol q.1.index = true := by
    simpa only [Weights.ordinary,Bool.not_not] using (List.mem_filter.mp hq).2
  simp only [fixedAt,he,↓reduceIte]

theorem Seated.advice_eval (h : Seated v n a cs k l) :
    (atImage v.cs (readAt s l δ)).advice =
      run (term l.memory) (schedule v a cs).committed.length (schedule v a cs).adviceQ.length := by
  simp only [atImage,Inputs.queries,Direct.inputs,Array.toList_map]
  exact h.advice

#assert_axioms Seated.fixed_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Seated.instance_public [propext, Classical.choice, Quot.sound] native []

end Bind

end Midfall.CheckedGenerator.Coverage.Flow
