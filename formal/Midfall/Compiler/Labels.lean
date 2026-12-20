import Midfall.Compiler.QuotientFold

/-! The order of commitment labels in the verifier query is computed at
compile time. This proof uses the actual insertion operation. Equal keys
merge even when their sum is zero. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Fold

open Midfall Midfall.Halo2 Midfall.Generator

variable {F : Type} [Field F] {G : Type} [Group G]

def insertKey (k : Bucket) : List Bucket → List Bucket
  | [] => [k]
  | c :: cs => if c == k then c :: cs else
      if optionNatLt k c then k :: c :: cs else c :: insertKey k cs

def keys (ks : List Bucket) : List Bucket :=
  ks.reverse.foldl (fun acc k => insertKey k acc) []

theorem keys_add (xs : List (Row F)) (k : Bucket) (v : F) :
    (groupedAdd xs k v).map Prod.fst = insertKey k (xs.map Prod.fst) := by
  unfold groupedAdd
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨c, w⟩
    rw [List.map_cons (f := Prod.fst) (a := (c,w)), insertKey, groupedAdd.go]
    simp only
    split
    · rfl
    · split
      · rfl
      · exact congrArg (c :: ·) ih

theorem keys_fold (xs acc : List (Row F)) (a y : F) :
    ((xs.foldl (fun st e =>
      (groupedAdd st.1 e.1 (st.2 * e.2), st.2 * y)) (acc, a)).1).map Prod.fst =
      (xs.map Prod.fst).foldl (fun ks k => insertKey k ks) (acc.map Prod.fst) := by
  induction xs generalizing acc a with
  | nil => rfl
  | cons e xs ih => rw [List.foldl_cons, ih, List.map_cons, List.foldl_cons, keys_add]

theorem keys_linear (xs : List (Row F)) (y : F) :
    (linearizationFold y xs).1.map Prod.fst = keys (xs.map Prod.fst) := by
  rw [linearizationFold, keys_fold, keys, ← List.map_reverse]; rfl

/-- The verifier includes only selectors that label a polynomial. Slots for
unused selectors remain in the generated MSM with coefficient zero. -/
def active (labels : List Bucket) (columns : List Nat) : List Nat :=
  columns.filter fun i => decide (some i ∈ keys labels)

theorem active_subset (labels : List Bucket) (columns : List Nat) :
    active labels columns ⊆ columns := fun _ h => (List.mem_filter.mp h).1

def labelsOK (labels : List Bucket) (columns : List Nat) (width : Nat) : Prop :=
  (keys labels).Nodup ∧
  (keys labels).filterMap id = active labels columns ∧
  (∀ i ∈ columns, i < width) ∧
  labels.any (fun k => match k with | some i => i ≥ width | none => false) = false

instance (labels : List Bucket) (columns : List Nat) (width : Nat) :
    Decidable (labelsOK labels columns width) := by
  unfold labelsOK
  infer_instance

def columns (xs : List (Row F)) : List Nat :=
  (xs.map Prod.fst).filterMap id

theorem bucket_of_absent (k : Bucket) (xs : List (Row F)) (h : k ∉ xs.map Prod.fst) :
    bucket k xs = 0 := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [bucket, term, ite_eq_right (Ne.symm h.1), ih h.2, add_zero]

theorem bucket_of_mem {k : Bucket} {x : F} {xs : List (Row F)}
    (hn : (xs.map Prod.fst).Nodup) (h : (k,x) ∈ xs) :
    bucket k xs = x := by
  induction xs with
  | nil => cases h
  | cons e xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with he|he
    · subst e
      rw [bucket, term, ite_eq_left rfl, bucket_of_absent _ _ hn.1, add_zero]
    · have ne : e.1 ≠ k := by
        intro hx; exact hn.1 (hx.symm ▸ List.mem_map_of_mem he)
      rw [bucket, term, ite_eq_right ne, zero_add, ih hn.2 he]

theorem bucket_cons_other (k : Bucket) (x : Row F) (xs : List (Row F)) (h : x.1 ≠ k) :
    bucket k (x :: xs) = bucket k xs := by rw [bucket, term, ite_eq_right h, zero_add]

omit [Field F] in
theorem column_mem {i : Nat} {xs : List (Row F)} :
    i ∈ columns xs ↔ some i ∈ xs.map Prod.fst := by
  simp [columns, List.mem_filterMap]

#assert_axioms keys_linear [propext, Classical.choice, Quot.sound] native []
#assert_axioms bucket_of_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms column_mem [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Fold
