import Midfall.Compiler.Coverage.Pcs.First

/-! Replacing segments without changing first-occurrence order. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs

variable {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}

omit [LawfulBEq α] in
theorem first_suffix (h : firsts xs = firsts ys) (zs : List α) :
    firsts (xs ++ zs) = firsts (ys ++ zs) := by
  unfold firsts at *
  rw [List.foldl_append,List.foldl_append,h]

theorem skip_all (xs ys : List α) (h : ∀ y ∈ ys, y ∈ xs) :
    firsts (xs ++ ys) = firsts xs := by
  induction ys using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton ys y ih =>
    rw [← List.append_assoc,old (List.mem_append_left _ (h y (List.mem_append_right _ List.mem_cons_self)))]
    exact ih fun _ hm => h _ (List.mem_append_left _ hm)

theorem first_right (xs ys zs : List α) (h : firsts ys = firsts zs) :
    firsts (xs ++ ys) = firsts (xs ++ zs) := by
  have t (us : List α) : firsts (xs ++ us) = firsts (xs ++ firsts us) := by
    induction us using List.reverseRecOn with
    | nil => rfl
    | append_singleton us y ih =>
      rw [first_push,← List.append_assoc]
      split
      next hy => rw [old (List.mem_append_right _ hy),ih]
      next => rw [← List.append_assoc]; exact first_suffix ih _
  rw [t ys,t zs,h]

theorem first_both (as bs cs ds : List α)
    (h : firsts as = firsts bs) (k : firsts cs = firsts ds) :
    firsts (as ++ cs) = firsts (bs ++ ds) := (first_suffix h _).trans (first_right _ _ _ k)

theorem first_same (a b : List α) (pre post : List α)
    (h : firsts a = firsts b) : firsts (pre ++ a ++ post) = firsts (pre ++ b ++ post) :=
  first_suffix (first_right _ _ _ h) _

end Pcs


#assert_axioms Pcs.first_suffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.skip_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.first_right [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.first_both [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.first_same [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
