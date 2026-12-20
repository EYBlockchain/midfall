import Midfall.Compiler.Coverage.Flow.PcsTypeStep

/-! Compositional scope checking for ascending, descending and enumerated streams of statements. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Ctx Names prototypes expressionAllowance)
open Source (Body)
open GenAst GenAstPcs

namespace PcsTyping

set_option maxRecDepth 32768
set_option maxHeartbeats 590000

open Syntax.Typing (Name atom main common line expr seq region region_eq seq_append)
open PcsCode (numbered)
open PcsText (Readable stems stem)
variable {s t u : String} {b c : Body} {x y z : E} {γ : Ctx}
    {n i j k p d ar : Nat} {sets : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

variable {e f g : Env} {v : Pool}

def family (e : Env) (s : String) (n : Nat) : Env :=
  ⟨e.fixed,fun y j => y = s ∧ j < n ∨ e.tags y j⟩

theorem family_zero (e : Env) (s : String) : family e s 0 = e := by
  simp only [family,Nat.not_lt_zero,and_false,false_or]

theorem family_next (e : Env) (s : String) (i : Nat) :
    family e s (i+1) = (family e s i).put s i := by
  unfold family Env.put mark
  congr 1
  funext t j
  simp only [Nat.lt_succ_iff,Nat.le_iff_lt_or_eq]
  apply propext
  tauto

theorem family_cell (e : Env) (s : String) (hi : i < n) :
    (family e s n).tags s i := .inl ⟨rfl,hi⟩

theorem family_fresh (h : ¬e.tags s i) : ¬ (family e s i).tags s i := by
  rintro (⟨_,hi⟩|hi)
  · exact (Nat.lt_irrefl _) hi
  · exact h hi

theorem Step.flatMap {α : Type} (xs : List α) {body : α → Body}
    (h : ∀ a ∈ xs, Step d e (body a) e) :
    Step d e (xs.flatMap body) e := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    exact (h a List.mem_cons_self).append
      (ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx)))

theorem Step.map {α : Type} (xs : List α) {s : α → S}
    (h : ∀ a ∈ xs, Step d e [s a] e) :
    Step d e (xs.map s) e := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    exact (h a List.mem_cons_self).cons (ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx)))

theorem Step.range (env : Nat → Env) {body : Nat → Body} (n : Nat)
    (h : ∀ i < n, Step d (env i) (body i) (env (i+1))) :
    Step d (env 0) ((List.range n).flatMap body) (env n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).append (h n (Nat.lt_succ_self _))

theorem Step.reverse (env : Nat → Env) {body : Nat → Body} {n : Nat} (hk : k ≤ n)
    (h : ∀ i, k ≤ i → i < n → Step d (env (i+1)) (body i) (env i)) :
    Step d (env n) (((List.range n).drop k).reverse.flatMap body) (env k) := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero hk; exact .nil
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl|hlt
    · rw [List.drop_eq_nil_of_le (by simp)]
      exact .nil
    have hk' : k ≤ n := by omega
    rw [List.range_succ,List.drop_append_of_le_length (by simpa using hk'),List.reverse_append,
      List.flatMap_append,List.reverse_singleton,List.flatMap_singleton]
    exact (h n hk' (Nat.lt_succ_self _)).append
      (ih hk' (fun i hi hi' => h i hi (Nat.lt_succ_of_lt hi')))

theorem enum_append {α : Type} (xs : List α) (x : α) :
    enumIdx (xs ++ [x]) = enumIdx xs ++ [(xs.length,x)] := by
  rw [enumIdx,List.length_append,List.length_singleton,List.range_succ,
    List.zip_append List.length_range]
  rfl

theorem enum_length {α : Type} (xs : List α) : (enumIdx xs).length = xs.length := by
  simp [enumIdx]

theorem Step.enumDrop {α : Type} (env : Nat → Env) {body : Nat × α → Body}
    (xs : List α) (hk : k ≤ xs.length)
    (h : ∀ i, k ≤ i → i < xs.length → ∀ x ∈ xs, Step d (env i) (body (i,x)) (env (i+1))) :
    Step d (env k) (((enumIdx xs).drop k).flatMap body) (env xs.length) := by
  induction xs using List.reverseRecOn with
  | nil => cases Nat.eq_zero_of_le_zero hk; exact .nil
  | append_singleton xs x ih =>
    rw [List.length_append,List.length_singleton] at hk h ⊢
    rcases Nat.eq_or_lt_of_le hk with rfl|hlt
    · rw [List.drop_eq_nil_of_le (by simp [enum_length])]
      exact .nil
    have hk' : k ≤ xs.length := by omega
    rw [enum_append,List.drop_append_of_le_length (by simpa only [enum_length] using hk'),
      List.flatMap_append,List.flatMap_singleton]
    exact (ih hk' (fun i hi hi' y hy =>
      h i hi (Nat.lt_succ_of_lt hi') _ (List.mem_append_left _ hy))).append
        (h xs.length hk' (Nat.lt_succ_self _) _ (by simp))

theorem Step.enum {α : Type} (env : Nat → Env) {body : Nat × α → Body} (xs : List α)
    (h : ∀ i, i < xs.length → ∀ x ∈ xs, Step d (env i) (body (i,x)) (env (i+1))) :
    Step d (env 0) ((enumIdx xs).flatMap body) (env xs.length) :=
  enumDrop env xs (Nat.zero_le _) (fun i _ => h i)

theorem single_map {α β : Type} (xs : List α) (g : α → β) :
    xs.flatMap (fun x => [g x]) = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,ih]; rfl

theorem Step.enumerate {α : Type} (env : Nat → Env) {s : Nat × α → S} (xs : List α)
    (h : ∀ i, i < xs.length → ∀ x ∈ xs, Step d (env i) [s (i,x)] (env (i+1))) :
    Step d (env 0) ((enumIdx xs).map s) (env xs.length) := by
  have he := Step.enum env (body := fun p => [s p]) xs h
  rw [single_map] at he
  exact he

#assert_axioms Step.enumerate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Step.reverse [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
