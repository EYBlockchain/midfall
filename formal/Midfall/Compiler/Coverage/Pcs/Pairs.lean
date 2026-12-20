import Midfall.Compiler.Coverage.Pcs.Pass
import Midfall.Generator.Certified

/-! Exact input and output indexing for checked traversals. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
variable {α β : Type} {xs : List α} {ys : List β} {f : α → Except Fault β}
  {a : α} {b : β} {i n : Nat}

theorem mapped_pairs (ok : xs.mapM f = .ok ys) : List.Forall₂ (fun a b => f a = .ok b) xs ys := by
  induction xs generalizing ys with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,hy,ok⟩ := Certified.cert_except_bind_ok ok
    obtain ⟨zs,hz,ok⟩ := Certified.cert_except_bind_ok ok
    cases ok
    exact .cons hy (ih hz)

theorem pair_mem_left {R : α → β → Prop} (h : List.Forall₂ R xs ys) (ha : a ∈ xs) :
    ∃ b ∈ ys, R a b := by
  induction h with
  | nil => cases ha
  | cons h _ ih =>
    rcases List.mem_cons.mp ha with rfl|h'
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨y,hy,hey⟩ := ih h'
      exact ⟨_,List.mem_cons_of_mem _ hy,hey⟩

theorem pair_mem_right {R : α → β → Prop} (h : List.Forall₂ R xs ys) (hb : b ∈ ys) :
    ∃ a ∈ xs, R a b := by
  induction h with
  | nil => cases hb
  | cons h _ ih =>
    rcases List.mem_cons.mp hb with rfl|h'
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨x,hx,hex⟩ := ih h'
      exact ⟨_,List.mem_cons_of_mem _ hx,hex⟩

theorem pair_at {R : α → β → Prop} (h : List.Forall₂ R xs ys) (hi : xs[i]? = some a) :
    ∃ b, ys[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hi
  | cons h _ ih =>
    cases i with
    | zero => cases hi; exact ⟨_,rfl,h⟩
    | succ i => exact ih hi

theorem injective_on {x y : α} {g : α → β}
    (h : (xs.map g).Nodup) (hx : x ∈ xs) (hy : y ∈ xs) (eq : g x = g y) : x = y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  have hi' : i < (xs.map g).length := by simpa
  have hj' : j < (xs.map g).length := by simpa
  have he := (List.Nodup.getElem_inj_iff h (hi := hi') (hj := hj')).mp (by simpa)
  subst j
  rfl

theorem of_set {x : α} (h : a ∈ xs.set i x) : a = x ∨ a ∈ xs := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_set]
  split
  · exact .inl rfl
  · exact .inr (List.getElem_mem _)

end Pcs


#assert_axioms Pcs.mapped_pairs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.pair_mem_left [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.pair_mem_right [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.pair_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.injective_on [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.of_set [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
