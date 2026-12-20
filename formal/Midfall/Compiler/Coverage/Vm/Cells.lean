import Midfall.Compiler.Coverage.Vm.Good

/-! Read-only symbolic operands in all three native callback families. Every cell originates in a binding validated against its absolute address. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Writes

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Direct (Tree Write)
open Direct.Structured (Bindings Output asTree covered)
open Vm (Term)

open Direct.Structured
open Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {v : Key} {n b a i j d k : Nat} {cs : Array Nat} {B : Bindings}
  {δ : FrR} {s : Streams} {l : Vm.Plan} {O : Output} {x y z : Vm.Term}
  {α β : Type} {xs : List α} {ys : List β}


structure Reader (v : Key) (B : Bindings) : Prop where
  cells : ∀ x ∈ B.input.cells v.cs, Good B 2 x

def SetOk (B : Bindings) (s : Permutation.SetEvaluated Vm.Term) : Prop :=
  Good B 2 s.permutationProductEval ∧ Good B 2 s.permutationProductNextEval ∧
    ∀ t ∈ s.permutationProductLastEval.toList, Good B 2 t

def LookupOk (B : Bindings) (e : Logup.Evals Vm.Term) : Prop :=
  Good B 2 e.multiplicitiesEval ∧ (∀ t ∈ e.helperEvals.toList, Good B 2 t) ∧
    Good B 2 e.accumulatorEval ∧ Good B 2 e.accumulatorNextEval

theorem address_map {ts : List Vm.Term} {ps : List Nat} (h : ts.mapM address = some ps) :
    ∀ z ∈ ts, ∃ p ∈ ps, z = load p := by
  induction ts generalizing ps with
  | nil => simp
  | cons x ts ih =>
    rw [List.mapM_cons] at h
    obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys,ht,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · refine ⟨p,List.mem_cons_self,?_⟩
      unfold address at hp
      split at hp <;> cases hp
      rfl
    · obtain ⟨q,hq,rfl⟩ := ih ht z hz
      exact ⟨q,List.mem_cons_of_mem _ hq,rfl⟩

theorem reader (hb : bindings v δ l = some B) : Reader v B := by
  have hd := (bindings_ok hb).2.2.2.2
  obtain ⟨I,_,h⟩ := Option.bind_eq_some_iff.mp (bindings_ok hb).1
  obtain ⟨ps,hp,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  refine ⟨?_⟩
  intro t ht
  obtain ⟨p,hp,rfl⟩ := address_map hp _ ht
  have := (hd p hp).2
  exact ⟨decide_eq_true ⟨rfl,show p < 2^256 by omega,hp⟩,le_rfl⟩

namespace Reader

abbrev vals (v : Key) (B : Bindings) := B.input.queries v.cs

theorem slot (h : Reader v B) {s : Direct.Slot} (hs : s ∈ querySlots v.cs) :
    Good B 2 (B.input.read s) :=
  h.cells _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hs)))

theorem beta (h : Reader v B) : Good B 2 B.input.beta := h.cells _ (by simp [Inputs.cells])
theorem theta (h : Reader v B) : Good B 2 B.input.theta := h.cells _ (by simp [Inputs.cells])
theorem gamma (h : Reader v B) : Good B 2 B.input.gamma := h.cells _ (by simp [Inputs.cells])
theorem point (h : Reader v B) : Good B 2 B.input.x := h.cells _ (by simp [Inputs.cells])
theorem challenge (h : Reader v B) : Good B 2 B.input.trash := h.cells _ (by simp [Inputs.cells])
theorem zero (h : Reader v B) : Good B 2 B.input.tri.l0 := h.cells _ (by simp [Inputs.cells])
theorem last (h : Reader v B) : Good B 2 B.input.tri.lLast := h.cells _ (by simp [Inputs.cells])
theorem blind (h : Reader v B) : Good B 2 B.input.tri.lBlind := h.cells _ (by simp [Inputs.cells])

theorem opening (h : Reader v B) (t : Vm.Term) (ht : t ∈ B.input.openings) : Good B 2 t :=
  h.cells _ (List.mem_append_right _ ht)

theorem sigma (h : Reader v B) : ∀ t ∈ B.input.common.permutationEvals.toList, Good B 2 t :=
  fun _ ht => h.opening _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ht)))

theorem sets (h : Reader v B) : ∀ s ∈ B.input.pe.toList, SetOk B s := by
  intro s hs
  have hc : ∀ t ∈ [s.permutationProductEval,s.permutationProductNextEval] ++
      s.permutationProductLastEval.toList, Good B 2 t :=
    fun _ ht => h.opening _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,hs,ht⟩))))
  simpa only [List.cons_append,List.nil_append,List.forall_mem_cons,SetOk] using hc

theorem lookups (h : Reader v B) : ∀ e ∈ B.input.le.toList, LookupOk B e := by
  intro e he
  have hc : ∀ t ∈ [e.multiplicitiesEval] ++ e.helperEvals.toList ++
      [e.accumulatorEval,e.accumulatorNextEval], Good B 2 t :=
    fun _ ht => h.opening _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,ht⟩)))
  simp only [List.cons_append,List.nil_append,List.forall_mem_cons,List.forall_mem_append] at hc
  exact ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1⟩

theorem trash (h : Reader v B) : ∀ e ∈ B.input.te.toList, Good B 2 e.trashEval :=
  fun _ he => h.opening _ (List.mem_append_right _ (List.mem_map_of_mem he))

theorem advice (h : Reader v B) : ∀ t ∈ (vals v B).advice.toList, Good B 2 t := by
  intro t ht
  simp only [vals,Inputs.queries,Direct.inputs,Array.toList_map] at ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  apply h.slot
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨q,hq,rfl⟩)))

theorem inst (h : Reader v B) : ∀ t ∈ (vals v B).inst.toList, Good B 2 t := by
  intro t ht
  simp only [vals,Inputs.queries,Direct.inputs,Array.toList_map] at ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  apply h.slot
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩))

theorem fixed (h : Reader v B) : ∀ t ∈ (vals v B).fixed.toList, Good B 2 t := by
  intro t ht
  simp only [vals,Inputs.queries,Direct.inputs,Array.toList_map] at ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  split
  · exact (Good.lit ..).mono (by decide)
  · rename_i hn
    apply h.slot
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_filterMap.mpr ⟨q,hq,ite_eq_right hn⟩)))

end Reader

#assert_axioms address_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms reader [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.sets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.lookups [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.trash [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.sigma [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.advice [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.inst [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.fixed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes

