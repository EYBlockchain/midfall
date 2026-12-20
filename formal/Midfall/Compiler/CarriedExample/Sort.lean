import Midfall.Tools.Done

/-! A fuelled kernel reduction for the standard stable merge sort.
The standard implementation uses an opaque well-foundedness proof in
the merge step. This copy reduces structurally and is equal for every
list and Boolean comparator. No order-law premises are introduced. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.CarriedExample.Sort

variable {α : Type} (le : α → α → Bool)

def merge : Nat → List α → List α → List α
  | 0,xs,ys => xs ++ ys
  | _+1,[],ys => ys
  | _+1,xs,[] => xs
  | n+1,x :: xs,y :: ys =>
    if le x y then x :: merge n xs (y :: ys) else y :: merge n (x :: xs) ys

theorem merge_eq (n : Nat) (xs ys : List α) (h : xs.length + ys.length ≤ n) :
    merge le n xs ys = List.merge xs ys le := by
  induction n generalizing xs ys with
  | zero =>
    cases xs
    · simp [merge]
    · simp at h
  | succ n ih =>
    cases xs with
    | nil => simp [merge]
    | cons x xs =>
      cases ys with
      | nil => simp [merge]
      | cons y ys =>
        rw [merge,List.merge]
        split <;> congr 1 <;> apply ih <;> simp only [List.length_cons] at * <;> omega

open List.MergeSort.Internal

def step : Nat → List α → List α
  | 0,xs => xs
  | _+1,[] => []
  | _+1,[x] => [x]
  | n+1,x :: y :: xs =>
    let lr := splitInTwo ⟨x :: y :: xs,rfl⟩
    merge le (n+1) (step n lr.1.val) (step n lr.2.val)

theorem step_eq (n : Nat) (xs : List α) (h : xs.length ≤ n) :
    step le n xs = List.mergeSort xs le := by
  induction n generalizing xs with
  | zero => cases xs <;> simp_all [step]
  | succ n ih =>
    match xs with
    | [] => simp [step]
    | [x] => simp [step]
    | x :: y :: xs =>
      rw [step,List.mergeSort]
      let lr := splitInTwo ⟨x :: y :: xs,rfl⟩
      have ha := lr.1.property
      have hb := lr.2.property
      simp only [List.length_cons] at ha hb h
      rw [ih _ (show lr.1.val.length ≤ n by omega),ih _ (show lr.2.val.length ≤ n by omega)]
      apply merge_eq
      rw [List.length_mergeSort,List.length_mergeSort]
      change lr.1.val.length + lr.2.val.length ≤ n+1
      omega

def sort (xs : List α) (r : α → α → Bool) : List α := step r xs.length xs

theorem replacement : @List.mergeSort.{0} = @sort := by
  funext A xs r
  exact (step_eq r xs.length xs (Nat.le_refl _)).symm

#assert_axioms replacement [propext, Quot.sound] native []

end Midfall.CheckedGenerator.CarriedExample.Sort

