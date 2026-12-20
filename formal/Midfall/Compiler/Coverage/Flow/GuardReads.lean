import Midfall.Compiler.Coverage.Flow.BindCheck

/-! The lookup-guard expression evaluator is total on admissible circuit terms. -/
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


structure Reader (v : Key) (B : Bindings) : Prop where
  slot : ∀ u ∈ querySlots v.cs, covered B (B.input.read u) = true
  theta : covered B B.input.theta = true
  beta : covered B B.input.beta = true

theorem reader (hb : Direct.Structured.bindings v δ l = some B) : Reader v B := by
  have hd := (bindings_ok hb).2.2.2.2
  have hx : ∀ p ∈ B.addresses, covered B (load p) = true := by
    intro p hp
    have := (hd p hp).2
    rw [load,covered]
    exact decide_eq_true ⟨rfl,by omega,hp⟩
  have hc : ∀ z ∈ B.input.cells v.cs, covered B z = true := by
    obtain ⟨i,_,h⟩ := Option.bind_eq_some_iff.mp (bindings_ok hb).1
    obtain ⟨ps,hp,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    change ∀ z ∈ i.cells v.cs, covered ⟨i,ps⟩ z = true
    suffices ∀ {xs : List Vm.Term} {ys : List Nat}, xs.mapM address = some ys →
        ∀ z ∈ xs, ∃ p ∈ ys, z = load p by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := this hp z hz
      exact hx _ hp
    intro xs ys eq
    induction xs generalizing ys with
    | nil => simp
    | cons x xs ih =>
      rw [List.mapM_cons] at eq
      obtain ⟨p,hp,eq⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨ps,ht,eq⟩ := Option.bind_eq_some_iff.mp eq
      cases eq
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · refine ⟨p,List.mem_cons_self,?_⟩
        unfold address at hp
        split at hp <;> cases hp
        rfl
      · obtain ⟨q,hq,rfl⟩ := ih ht z hz
        exact ⟨q,List.mem_cons_of_mem _ hq,rfl⟩
  refine ⟨?_,hc _ (by simp [Inputs.cells]),hc _ (by simp [Inputs.cells])⟩
  exact fun u hu => hc _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨u,hu,rfl⟩)))

def numbered (xs : Array Vm.Term) (i : Option Nat) : Except Fault Vm.Term :=
  match i with
  | none => .error (.panic "unnumbered family query")
  | some j => Permutation.atIndex xs j "missing family query"

def Good (B : Bindings) (e : Except Fault Vm.Term) :=
  ∃ z, e = .ok z ∧ covered B z = true

theorem query_good {qs : Array (Column × Rotation)} {i : Option Nat} {c : Nat} {d : Int}
    (h : Coverage.Site qs i c d) (f : Nat → Int → Vm.Term)
    (hc : ∀ q ∈ qs.toList, covered B (f q.1.index q.2.int) = true) :
    Good B (numbered (Direct.inputs qs f) i) := by
  unfold Coverage.Site at h
  cases i with
  | none => contradiction
  | some j =>
    rw [Option.bind_some] at h
    obtain ⟨q,hq,_⟩ := Option.map_eq_some_iff.mp h
    refine ⟨_,?_,hc q (List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using hq : qs.toList[j]? = some q))⟩
    rw [numbered,Direct.inputs,Permutation.atIndex,Array.getElem?_map,hq]; rfl

theorem Reader.expr (h : Reader v B) {e : Expression (Fr r)} (he : Coverage.Term v.cs e) :
    Good B (Expression.evaluate (symbolicCallbacks (B.input.queries v.cs)) e) := by
  induction e with
  | constant => exact ⟨_,rfl,rfl⟩
  | challenge | selector => exact False.elim he
  | fixed q =>
    rw [Coverage.Term] at he
    refine query_good he (fun c t =>
      if v.cs.hasSimpleSelectorCol c then .lit 1 else B.input.read (.fixed c t)) ?_
    intro q hq
    split
    · rfl
    · rename_i hn
      apply h.slot
      simp only [querySlots,List.mem_append,List.mem_filterMap]
      exact Or.inl (Or.inl (Or.inr ⟨q,hq,ite_eq_right hn⟩))
  | advice q =>
    rw [Coverage.Term] at he
    refine query_good he.2 (fun c t => B.input.read (.advice c t)) ?_
    intro q hq
    apply h.slot
    simp only [querySlots,List.mem_append,List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨q,hq,rfl⟩))
  | «instance» q =>
    rw [Coverage.Term] at he
    refine query_good he (fun c t => B.input.read (.instanceCol c t)) ?_
    intro q hq
    apply h.slot
    simp only [querySlots,List.mem_append,List.mem_map]
    exact Or.inl (Or.inr ⟨q,hq,rfl⟩)
  | negated e ih | scaled e _ ih =>
    rw [Coverage.Term] at he
    obtain ⟨x,hx,hg⟩ := ih he
    rw [Expression.evaluate,hx]
    exact ⟨_,rfl,by simp [covered,hg]⟩
  | sum x y ix iy | product x y ix iy =>
    rw [Coverage.Term] at he
    obtain ⟨a,ha,hg⟩ := ix he.1
    obtain ⟨b,hb,hh⟩ := iy he.2
    rw [Expression.evaluate,ha,hb]
    exact ⟨_,rfl,by simp [covered,hg,hh]⟩

#assert_axioms Reader.expr [propext, Classical.choice, Quot.sound] native []
#assert_axioms reader [propext, Classical.choice, Quot.sound] native []

end Guards

end Midfall.CheckedGenerator.Coverage.Flow
