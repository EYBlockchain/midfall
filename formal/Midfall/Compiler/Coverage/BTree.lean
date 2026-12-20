import Midfall.Compiler.Coverage.Phases

/-! Set coverage for commitment and opening schedules. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator

theorem insert_mem (z x : Nat) (xs : List Nat) :
    z ∈ btreeSetInsert natCmp x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [btreeSetInsert]
  | cons y ys ih =>
    rw [btreeSetInsert]
    by_cases hl : x < y
    · simp [natCmp,hl]
    by_cases he : x = y
    · subst x; simp [natCmp]
    simp [natCmp,hl,he,ih,or_left_comm]

theorem insert_lt (x : Nat) (xs : List Nat) (hs : xs.Pairwise (· < ·)) :
    (btreeSetInsert natCmp x xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [btreeSetInsert]
  | cons y ys ih =>
    obtain ⟨h,t⟩ := List.pairwise_cons.mp hs
    rw [btreeSetInsert]
    by_cases hl : x < y
    · simp only [natCmp,hl,ite_true]
      exact List.pairwise_cons.mpr ⟨by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hl
        · exact lt_trans hl (h _ ha),hs⟩
    by_cases he : x = y
    · subst x; simpa [natCmp] using hs
    simp only [natCmp,hl,beq_iff_eq,he,ite_false]
    exact List.pairwise_cons.mpr ⟨by
      intro a ha
      rcases (insert_mem _ _ _).mp ha with rfl | ha
      · omega
      · exact h _ ha, ih t⟩

private theorem tree_aux (xs ys : List Nat) (hs : ys.Pairwise (· < ·)) :
    let zs := xs.foldl (fun acc x => btreeSetInsert natCmp x acc) ys
    zs.Pairwise (· < ·) ∧ ∀ z, z ∈ zs ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [hs]
  | cons x xs ih =>
    obtain ⟨h,t⟩ := ih _ (insert_lt x _ hs)
    exact ⟨h,fun z => by
      rw [List.foldl_cons,t,insert_mem,List.mem_cons]
      tauto⟩

theorem tree_mem (z : Nat) (xs : List Nat) : z ∈ btreeSetFromList natCmp xs ↔ z ∈ xs := by
  simpa [btreeSetFromList] using (tree_aux xs [] (by simp)).2 z

theorem tree_range (xs : List Nat) (n : Nat) (h : ∀ z, z ∈ xs ↔ z ∈ List.range n) :
    (btreeSetFromList natCmp xs).length = n := by
  have hs : (btreeSetFromList natCmp xs).Nodup :=
    (tree_aux xs [] (by simp)).1.imp (fun hlt => ne_of_lt hlt)
  have hp := (List.perm_ext_iff_of_nodup hs (List.nodup_range (n := n))).mpr
    (fun z => (tree_mem z xs).trans (h z))
  exact hp.length_eq.trans List.length_range


#assert_axioms insert_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms insert_lt [propext, Classical.choice, Quot.sound] native []
#assert_axioms tree_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms tree_range [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
