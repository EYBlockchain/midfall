import Midfall.Proofs.Lists

/-!
# Midfall.Proofs.Grouping.Firsts: the different elements of a list

## Purpose
The Rust verifier groups its opening queries by walking over them and numbering what it has not yet
seen: points, commitments, sets of points. All three are the same function on lists: keep each
element at its first occurrence. This file defines that function and what the grouping needs of it.
Layer: all.

## Main definitions
* `addNew`: put an element at the end of a list, unless it is there.
* `firsts`: the different elements of a list, in the order of their first occurrence.

## Main statements
* `mem_firsts`, `firsts_nodup`: the same elements, each once.
* `firsts_map`: an injective map can be applied before or after.
* `idxOf_map`, `idxOf_addNew`: the number of an element changes neither under an injective map nor
  when an element is added.

## Proof strategy
Induction on the list, from the end where `firsts` is concerned: it is a left fold.

## Assumptions
None.

## Not covered
The grouping itself: `Pass1`, `Passes` and `Result` of this folder.

## References
Rust `proofs/src/poly/kzg/utils.rs:37-133` (`construct_intermediate_sets`);
`Midfall/Reference/Exec/Kzg/Utils.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Grouping

open Midfall Midfall.Halo2

section Firsts
variable {A B : Type} [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B]

/-- Put an element at the end of a list, unless it is there. -/
def addNew (l : List A) (x : A) : List A := if x ∈ l then l else l ++ [x]

/-- **The different elements of a list, in the order in which they first occur.** -/
def firsts (l : List A) : List A := l.foldl addNew []

/-- One element more at the end. -/
theorem firsts_snoc (l : List A) (x : A) : firsts (l ++ [x]) = addNew (firsts l) x := by
  unfold firsts
  rw [List.foldl_append]
  rfl

/-- The elements of `addNew`. -/
theorem mem_addNew {l : List A} {x a : A} : a ∈ addNew l x ↔ a ∈ l ∨ a = x := by
  unfold addNew
  split
  · rename_i h
    exact ⟨.inl, fun h' => h'.elim id fun e => e ▸ h⟩
  · simp

/-- `firsts` has the same elements. -/
theorem mem_firsts {l : List A} {a : A} : a ∈ firsts l ↔ a ∈ l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih => rw [firsts_snoc, mem_addNew, ih]; simp

/-- `addNew` does not make a repetition. -/
theorem addNew_nodup {l : List A} (h : l.Nodup) (x : A) : (addNew l x).Nodup := by
  unfold addNew
  split
  · exact h
  · rename_i hx
    exact List.nodup_append.mpr ⟨h, List.nodup_singleton x, fun a ha b hb e => by
      rw [List.mem_singleton] at hb
      exact hx (hb ▸ e ▸ ha)⟩

/-- `firsts` has each element once. -/
theorem firsts_nodup (l : List A) : (firsts l).Nodup := by
  induction l using List.reverseRecOn with
  | nil => exact List.nodup_nil
  | append_singleton l x ih => rw [firsts_snoc]; exact addNew_nodup ih x

/-- A map that is injective on the list keeps the order of the first occurrences. -/
theorem firsts_map {f : A → B} : ∀ {l : List A}, (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) →
    firsts (l.map f) = (firsts l).map f := by
  intro l
  induction l using List.reverseRecOn with
  | nil => exact fun _ => rfl
  | append_singleton l x ih =>
    intro h
    rw [List.map_append, List.map_singleton, firsts_snoc, firsts_snoc,
      ih fun a ha b hb => h a (by simp [ha]) b (by simp [hb])]
    have : f x ∈ (firsts l).map f ↔ x ∈ firsts l := by
      constructor
      · intro hm
        obtain ⟨a, ha, e⟩ := List.mem_map.mp hm
        exact h a (by simp [mem_firsts.mp ha]) x (by simp) e ▸ ha
      · exact List.mem_map_of_mem
    unfold addNew
    simp only [this]
    split <;> simp

/-- The position of an element after a map that is injective on the list. -/
theorem idxOf_map {f : A → B} : ∀ {l : List A} {a : A}, a ∈ l →
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).idxOf (f a) = l.idxOf a
  | x :: l, a, ha, h => by
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons]
    by_cases e : x = a
    · simp [e]
    · have hf : f x ≠ f a := fun hf => e (h x (by simp) a ha hf)
      have hl : a ∈ l := by
        rcases List.mem_cons.mp ha with rfl | hl
        · exact absurd rfl e
        · exact hl
      simp only [beq_false_of_ne e, beq_false_of_ne hf]
      rw [idxOf_map hl fun x hx y hy => h x (by simp [hx]) y (by simp [hy])]

/-- Adding an element at the end changes no position. -/
theorem idxOf_addNew {l : List A} {a : A} (h : a ∈ l) (x : A) :
    (addNew l x).idxOf a = l.idxOf a := by
  unfold addNew
  split
  · rfl
  · exact List.idxOf_append_of_mem h

/-- The search for an element is its position. -/
theorem findIdx?_eq (l : List A) (x : A) :
    l.findIdx? (fun p => p == x) = if x ∈ l then some (l.idxOf x) else none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findIdx?_cons, List.idxOf_cons]
    by_cases e : a = x
    · simp [e]
    · have e' : ¬ x = a := fun h => e h.symm
      simp only [beq_false_of_ne e, ih, List.mem_cons, e', false_or]
      split <;> simp_all

/-- The value at the position of an element. -/
theorem getElem?_idxOf {l : List A} {x : A} (h : x ∈ l) : l[l.idxOf x]? = some x := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]

end Firsts

end Midfall.Proofs.Grouping
