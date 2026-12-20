import Midfall.Compiler.Coverage.StreamLength

/-! Coverage of the opening schedule, including deduplicated set identifiers. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator

namespace Streams
variable (s : Streams)

def mult (q : PcsQuerySource) : Bool :=
  match q with
  | .lookupMultiplicity _ => true
  | _ => false

def helper (q : PcsQuerySource) : Bool :=
  match q with
  | .lookupHelper _ _ => true
  | _ => false

def trashRead (q : PcsQuerySource) : Bool :=
  match q with
  | .trash _ => true
  | _ => false

def acc (q : PcsQuerySource) : Option Nat :=
  match q with
  | .lookupAccumulator i _ => some i
  | _ => none

def perm (q : PcsQuerySource) : Option Nat :=
  match q with
  | .permutationZ i _ => some i
  | _ => none

private theorem pz (i : Nat) :
    (s.zSources i).filter mult = [] ∧
    (s.zSources i).filter helper = [] ∧
    (s.zSources i).filter trashRead = [] ∧
    (s.zSources i).filterMap acc = [] ∧
    (∀ j, j ∈ (s.zSources i).filterMap perm ↔ i = j) := by
  unfold zSources; split <;> refine ⟨rfl,rfl,rfl,rfl,?_⟩ <;>
    intro j
  · change (j ∈ [i,i,i] ↔ _); simp; exact eq_comm
  · change (j ∈ [i,i] ↔ _); simp; exact eq_comm

private theorem pl (p : Nat × Nat) :
    (lSources p).filter mult = [.lookupMultiplicity p.1] ∧
    (lSources p).filter helper = (List.range p.2).map (.lookupHelper p.1 ·) ∧
    (lSources p).filter trashRead = [] ∧
    (lSources p).filterMap acc = [p.1,p.1] ∧
    (lSources p).filterMap perm = [] := by
  simp only [lSources,List.filter_append,List.filterMap_append,List.filter_cons,
    List.filterMap_cons,List.filter_map,List.filterMap_map,Function.comp_def,mult,helper,
    trashRead,acc,perm]
  simp

theorem multiplicities : (s.pcs.filter mult).length = s.chunks.length := by
  simp only [pcs,List.filter_append,List.filter_flatten,List.map_map,Function.comp_def,
    (s.pz _).1,(pl _).1]
  simp [mult,List.filter_map,Function.comp_def,List.length_flatten,List.map_const',indexed_len]

theorem helper_count : (s.pcs.filter helper).length = s.chunks.sum := by
  simp only [pcs,List.filter_append,List.filter_flatten,List.map_map,Function.comp_def,
    (s.pz _).2.1,(pl _).2.1]
  simp [helper,List.filter_map,Function.comp_def,List.length_flatten,List.map_const',indexed_snd]

theorem trash_count : (s.pcs.filter trashRead).length = s.trash := by
  simp only [pcs,List.filter_append,List.filter_flatten,List.map_map,Function.comp_def,
    (s.pz _).2.2.1,(pl _).2.2.1]
  simp [trashRead,List.filter_map,Function.comp_def,List.map_const']

theorem accumulator_count :
    (btreeSetFromList natCmp (s.pcs.filterMap acc)).length = s.chunks.length := by
  apply tree_range
  intro i
  rw [← s.indexed_fst]
  simp only [pcs,List.filterMap_append,List.filterMap_flatten,List.map_map,Function.comp_def,
    (s.pz _).2.2.2.1,(pl _).2.2.2.1]
  simp [acc,List.filterMap_map,Function.comp_def,List.map_const',eq_comm]

theorem set_count :
    (btreeSetFromList natCmp (s.pcs.filterMap perm)).length = s.sets := by
  apply tree_range
  intro i
  simp only [pcs,List.filterMap_append,List.filterMap_flatten,List.map_map,Function.comp_def,
    (pl _).2.2.2.2]
  simp only [List.mem_append,List.mem_flatten,List.mem_map]
  simp [perm,List.filterMap_map,Function.comp_def,(s.pz _).2.2.2.2]

theorem last : s.pcs.getLast? = some .linearization := by simp [pcs]

theorem disjoint (h : s.Fits) :
    (s.plan.quotientTraceIds.any fun i => i ∈ s.plan.pcsQueryTraceIds) = false := by
  rw [List.any_eq_false]
  intro i hi hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨k,hk,he⟩ := List.mem_map.mp (of_decide_eq_true hx)
  rw [List.mem_range] at hk
  have hh := h.traces
  change 2000 + k = 30000 + j at he
  omega

theorem opened (h : s.Fits) :
    ((List.range s.adv).filter fun i =>
      !(i ∈ btreeSetFromList natCmp (s.adviceQ.map QueryKey.column))) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro i hi
  simp [tree_mem,h.covered i hi]

end Streams


#assert_axioms Streams.multiplicities [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.helper_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.trash_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.accumulator_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.set_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.last [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.disjoint [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.opened [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
