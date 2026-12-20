import Midfall.Compiler.Coverage.StreamLength

/-! Read validation at each kind of evaluation. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator

namespace Streams
variable (s : Streams)

def isSelector (e : EvalRead) : Bool :=
  match e with
  | .fixed q => q.column ∈ s.selectors
  | _ => false

def isZ (e : EvalRead) : Bool :=
  match e with
  | .permutationZ _ _ => true
  | _ => false

def isLookup (e : EvalRead) : Bool :=
  match e with
  | .lookupMultiplicity _ | .lookupHelper _ _ | .lookupAccumulator _ _ => true
  | _ => false

def instanceOf (e : EvalRead) : Option QueryKey :=
  match e with
  | .committedInstance q => some q
  | _ => none

private theorem z_pred (i : Nat) :
    (s.zReads i).any s.isSelector = false ∧
    (s.zReads i).filter isZ = s.zReads i ∧
    (s.zReads i).filter isLookup = [] ∧
    (s.zReads i).filterMap instanceOf = [] := by
  unfold zReads; split <;> simp [isZ,isLookup,isSelector,instanceOf]

private theorem l_pred (p : Nat × Nat) :
    (lReads p).any s.isSelector = false ∧
    (lReads p).filter isZ = [] ∧
    (lReads p).filter isLookup = lReads p ∧
    (lReads p).filterMap instanceOf = [] := by
  simp [lReads,isZ,isLookup,isSelector,instanceOf,List.filter_map,List.any_map,
    Function.comp_def]
  constructor <;> rintro a (⟨i,_,rfl⟩ | rfl | rfl) <;> rfl

private theorem ordinary_ok : (s.ordinary.map EvalRead.fixed).any s.isSelector = false := by
  rw [List.any_eq_false]
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  simpa [isSelector] using (List.mem_filter.mp hq).2

theorem noSelectors : s.evals.any s.isSelector = false := by
  simp only [evals,List.any_append,List.any_flatten,List.any_map,Function.comp_def,
    (s.z_pred _).1,(s.l_pred _).1]
  simpa [isSelector,List.any_map,Function.comp_def] using s.ordinary_ok

theorem z_evals : (s.evals.filter isZ).length = zCount s.sets := by
  rw [← z_reads]
  simp only [evals,List.filter_append,List.filter_flatten,List.map_map,Function.comp_def,
    (s.z_pred _).2.1,(s.l_pred _).2.1]
  simp [List.filter_map,isZ,Function.comp_def,List.map_const']

theorem l_evals : (s.evals.filter isLookup).length = s.chunks.sum + 3 * s.chunks.length := by
  rw [← lookup_reads]
  simp only [evals,List.filter_append,List.filter_flatten,List.map_map,Function.comp_def,
    (s.z_pred _).2.2.1,(s.l_pred _).2.2.1]
  simp [List.filter_map,isLookup,Function.comp_def,List.map_const']

theorem instances : s.evals.filterMap instanceOf = s.committed := by
  simp only [evals,List.filterMap_append,List.filterMap_flatten,List.map_map,Function.comp_def,
    (s.z_pred _).2.2.2,(s.l_pred _).2.2.2]
  simp [List.filterMap_map,instanceOf,Function.comp_def,List.map_const']

end Streams


#assert_axioms Streams.noSelectors [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.z_evals [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.l_evals [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.instances [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
