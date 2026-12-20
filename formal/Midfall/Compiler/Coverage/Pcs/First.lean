import Midfall.Compiler.Coverage.Pcs.Lists

/-! First-occurrence order and total rotation numbering. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs

abbrev ecTest : BEq EcPoint := ⟨ecPointBeq⟩
attribute [local instance] ecTest

theorem ec_true (a b : EcPoint) : ecPointBeq a b = true ↔ a = b := by
  rcases a with ⟨⟨la,va⟩⟩
  rcases b with ⟨⟨lb,vb⟩⟩
  cases la <;> cases lb <;> cases va <;> cases vb <;>
    simp [ecPointBeq,ptrBeq,locationBeq,valueBeq]

theorem ecLaw : LawfulBEq EcPoint where
  rfl := (ec_true _ _).mpr rfl
  eq_of_beq := (ec_true _ _).mp

attribute [local instance] ecLaw

variable {α β : Type} [BEq α] [LawfulBEq α] {xs : List α} {a b : α}

def firsts (ys : List α) : List α := ys.foldl (fun l x => if l.contains x then l else l ++ [x]) []

theorem first_mem (a : α) (xs : List α) : a ∈ firsts xs ↔ a ∈ xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs y ih =>
    have h : firsts (xs ++ [y]) = if (firsts xs).contains y then firsts xs else firsts xs ++ [y] :=
      List.foldl_append
    rw [h,List.mem_append,List.mem_singleton]
    split
    next hy =>
      simp only [List.contains_iff_mem] at hy
      exact ⟨fun h => .inl (ih.mp h),fun h => h.elim ih.mpr (fun e => e ▸ hy)⟩
    next => simp only [List.mem_append,List.mem_singleton,ih]

theorem first_push (xs : List α) (a : α) :
    firsts (xs ++ [a]) = if a ∈ xs then firsts xs else firsts xs ++ [a] := by
  have h : firsts (xs ++ [a]) = if (firsts xs).contains a then firsts xs else firsts xs ++ [a] :=
    List.foldl_append
  simpa only [List.contains_iff_mem,first_mem] using h

theorem old (h : a ∈ xs) : firsts (xs ++ [a]) = firsts xs := by rw [first_push,ite_eq_left h]
theorem new (h : a ∉ xs) : firsts (xs ++ [a]) = firsts xs ++ [a] := by rw [first_push,ite_eq_right h]

theorem first_nd (xs : List α) : (firsts xs).Nodup := by
  induction xs using List.reverseRecOn with
  | nil => exact List.nodup_nil
  | append_singleton xs y ih =>
    rw [first_push]
    split
    · exact ih
    next h =>
      simp [List.nodup_append,ih,first_mem]
      exact fun _ hm he => h (he ▸ hm)

theorem first_le (xs : List α) : (firsts xs).length ≤ xs.length := by
  induction xs using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton xs y ih =>
    rw [first_push]
    split <;> simp only [List.length_append,List.length_singleton] <;> omega

def pos (xs : List α) (a : α) : Nat := (firsts xs).idxOf a

theorem pos_lt (h : a ∈ xs) : pos xs a < (firsts xs).length :=
  List.idxOf_lt_length_of_mem ((first_mem _ _).mpr h)

theorem pos_keep (h : a ∈ xs) (b : α) : pos (xs ++ [b]) a = pos xs a := by
  unfold pos
  rw [first_push]
  split
  · rfl
  · exact List.idxOf_append_of_mem ((first_mem _ _).mpr h)

theorem pos_push (xs : List α) (a : α) : pos (xs ++ [a]) a = pos xs a := by
  by_cases h : a ∈ xs
  · exact pos_keep h _
  have hm := mt (first_mem _ _).mp h
  simp [pos,new h,List.idxOf_append_of_notMem hm,List.idxOf_eq_length hm]

theorem pos_inj (ha : a ∈ xs) (hb : b ∈ xs) (h : pos xs a = pos xs b) : a = b := by
  have h₁ : (firsts xs)[pos xs a]'(pos_lt ha) = a := List.getElem_idxOf (pos_lt ha)
  have h₂ : (firsts xs)[pos xs b]'(pos_lt hb) = b := List.getElem_idxOf (pos_lt hb)
  exact h₁.symm.trans ((getElem_congr rfl h (pos_lt ha)).trans h₂)

theorem pos_find (h : a ∈ xs) :
    ((firsts xs).findIdx? fun c => c == a) = some (pos xs a) :=
  List.findIdx?_eq_some_of_exists ⟨a,(first_mem _ _).mpr h,by simp⟩

theorem pos_absent (h : a ∉ xs) :
    ((firsts xs).findIdx? fun c => c == a) = none ∧ pos xs a = (firsts xs).length := by
  refine ⟨List.findIdx?_eq_none_iff.mpr ?_,List.idxOf_eq_length (mt (first_mem _ _).mp h)⟩
  intro y hy
  exact Bool.eq_false_iff.mpr (fun he => h ((eq_of_beq he) ▸ (first_mem _ _).mp hy))

end Pcs


#assert_axioms Pcs.ec_true [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.ecLaw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.first_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.first_push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.old [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.new [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.first_nd [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.first_le [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.pos_lt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.pos_keep [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.pos_push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.pos_inj [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.pos_find [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.pos_absent [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
