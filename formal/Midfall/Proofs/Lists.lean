import Midfall.Reference.Exec.Kzg.MultiOpen

/-!
# Midfall.Proofs.Lists: runs with errors, and lists

## Purpose
Small facts that the proofs of several parts need, stated once: how a run in the error monad that
ended well is taken apart, the two sorts of the Reference, reading and writing a position of a list,
and the largest number of a list. `Quotient/`, `Coverage/` and `Algebra/` use them. Layer: all.

## Main definitions
None.

## Main statements
* `bind_ok`: a run of two steps that ended well: both steps did. `guard_ok`: a test that throws did
  not find its condition. `mapError_ok`: another name for the error changes no result.
  `mapM_of_ok`: a walk whose steps all succeed.
* `natSort_perm`, `natSort_sorted`, `sortById_perm`: the sorts change only the order, and the first
  one sorts.
* `listAt_eq`, `listReplaceAt_eq`: the Reference's reading and writing of a position are those of
  the library. `findIdx?_congr`, `find?_congr`, `idxOf?_lt`: searches.
* `le_foldl_max`, `foldl_max_le`: the largest number of a list. `size_flatMap`: records of equal
  length one after the other. `nodup_eraseDups`: a list without its repetitions has none.

## Proof strategy
Induction on the list, or the two cases of `Except`.

## Assumptions
None.

## Not covered
Lists of statements and of names (`Midfall/Proofs/Code.lean`).

## References
`Midfall/Reference/Exec/Kzg/Utils.lean` (`listAt`, `listReplaceAt`, `natSort`),
`Midfall/Reference/Exec/Kzg/MultiOpen.lean` (`sortById`).
-/

set_option autoImplicit false

namespace Midfall.Proofs

open Midfall Midfall.Halo2

/-! ### Runs with errors -/

section Except
variable {ε ε' α β : Type}

/-- **A run of two steps that ended well**: its first step did, and so did the rest, from the result
    of the first. -/
theorem bind_ok {x : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- **A test that throws did not find its condition**, and the run went on. `hx` says that the
    branch of the condition does not end in the result: for `throw e`, alone or with more steps
    after it, the default proof does. -/
theorem guard_ok {c : Prop} [Decidable c] {x y : Except ε α} {b : α}
    (h : (if c then x else y) = .ok b) (hx : x ≠ .ok b := by intro h; cases h) :
    ¬ c ∧ y = .ok b := by
  by_cases hc : c
  · exact absurd ((ite_eq_left hc).symm.trans h) hx
  · exact ⟨hc, (ite_eq_right hc).symm.trans h⟩

/-- Another name for the reason of a failure changes no result. -/
theorem mapError_ok {x : Except ε α} {g : ε → ε'} {a : α} (h : x.mapError g = .ok a) :
    x = .ok a := by
  cases x with
  | error e => cases h
  | ok b => cases h; rfl

/-- **A walk whose function succeeds on every element gives the list of the results.** The converse
    is `Quotient.mapM_ok`. -/
theorem mapM_of_ok {f : α → Except ε β} {g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = .ok (g x)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x (by simp), mapM_of_ok fun z hz => h z (by simp [hz])]
    rfl

end Except

/-! ### The sorts of the Reference -/

/-- Sorted insertion keeps the elements. -/
theorem natInsert_perm (a : ℕ) : ∀ l : List ℕ, (natSort.insert a l).Perm (a :: l)
  | [] => .refl _
  | b :: l => by
      unfold natSort.insert
      split
      · exact .refl _
      · exact ((natInsert_perm a l).cons b).trans (.swap a b l)

/-- **Sorting numbers changes only the order.** -/
theorem natSort_perm : ∀ l : List ℕ, (natSort l).Perm l
  | [] => .refl _
  | a :: l => (natInsert_perm a _).trans ((natSort_perm l).cons a)

/-- Inserting into a sorted list gives a sorted list. -/
theorem natInsert_sorted (a : ℕ) : ∀ l : List ℕ, l.Pairwise (· ≤ ·) →
    (natSort.insert a l).Pairwise (· ≤ ·)
  | [], _ => by simp [natSort.insert]
  | b :: l, h => by
      unfold natSort.insert
      split
      · next hab =>
        refine List.pairwise_cons.2 ⟨fun c hc => ?_, h⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hab
        · exact hab.trans ((List.pairwise_cons.1 h).1 c hc)
      · next hab =>
        refine List.pairwise_cons.2 ⟨fun c hc => ?_,
          natInsert_sorted a l (List.pairwise_cons.1 h).2⟩
        rcases List.mem_cons.1 ((natInsert_perm a l).mem_iff.1 hc) with rfl | hc
        · omega
        · exact (List.pairwise_cons.1 h).1 c hc

/-- The sorted list is sorted. -/
theorem natSort_sorted : ∀ l : List ℕ, (natSort l).Pairwise (· ≤ ·)
  | [] => .nil
  | a :: l => natInsert_sorted a _ (natSort_sorted l)

/-- One set of numbers has one sorted list. -/
theorem natSort_congr {l l' : List ℕ} (h : l.Perm l') : natSort l = natSort l' :=
  (((natSort_perm l).trans h).trans (natSort_perm l').symm).eq_of_pairwise
    (fun _ _ _ _ => Nat.le_antisymm) (natSort_sorted l) (natSort_sorted l')

/-- **Sorting the point sets by a key changes only the order.** -/
theorem sortById_perm (key : ℕ → ℕ × ℕ) : ∀ l : List ℕ, (MultiPrepare.sortById key l).Perm l
  | [] => .refl _
  | x :: l => by
    have ins : ∀ (x : ℕ) (l : List ℕ), (MultiPrepare.sortById.insert key x l).Perm (x :: l) := by
      intro x l
      induction l with
      | nil => exact .refl _
      | cons y l ih =>
        unfold MultiPrepare.sortById.insert
        split
        · exact .refl _
        · exact (ih.cons y).trans (.swap x y l)
    exact (ins x _).trans ((sortById_perm key l).cons x)

/-! ### Positions -/

/-- Reading a position, as the library has it. -/
theorem listAt_eq {A : Type} (l : List A) (i : ℕ) : listAt l i = l[i]? := by
  simp [listAt, List.head?_drop]

/-- Writing a position, as the library has it. -/
theorem listReplaceAt_eq {A : Type} (l : List A) (i : ℕ) (v : A) :
    listReplaceAt l i v = l.set i v := by
  unfold listReplaceAt
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => rw [listReplaceAt.go, ih, List.set_cons_succ]

/-- Two tests that agree on a list's elements find the same position. -/
theorem findIdx?_congr {A : Type} {l : List A} {c d : A → Bool} (h : ∀ a ∈ l, c a = d a) :
    l.findIdx? c = l.findIdx? d := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.findIdx?_cons, List.findIdx?_cons, h a List.mem_cons_self,
        ih fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- Two tests that agree on a list's elements find the same element. -/
theorem find?_congr {A : Type} {l : List A} {c d : A → Bool} (h : ∀ a ∈ l, c a = d a) :
    l.find? c = l.find? d := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self,
        ih fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- The position that a search returns is below the length of the list. -/
theorem idxOf?_lt {A : Type} [BEq A] {l : List A} {a : A} {i : ℕ} (h : l.idxOf? a = some i) :
    i < l.length := by
  rw [List.idxOf?, List.findIdx?_eq_some_iff_getElem] at h
  exact h.1

/-! ### Sizes -/

/-- **A list's largest number is at least its start and every element.** -/
theorem le_foldl_max (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
      have ⟨h1, h2⟩ := ih (max a b)
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by omega, by omega, h2⟩

/-- A list's largest number is at most `b` if its start and every element are. -/
theorem foldl_max_le {l : List ℕ} {a b : ℕ} (ha : a ≤ b) (h : ∀ x ∈ l, x ≤ b) :
    l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => exact ha
  | cons x l ih =>
      exact ih (max_le ha (h x (by simp))) fun y hy => h y (by simp [hy])

/-- Records of `n` bytes one after the other. -/
theorem size_flatMap {l : Array ByteArray} {n : ℕ} (h : ∀ c ∈ l, c.size = n) :
    (l.flatMap (·.data)).size = n * l.size := by
  rw [Array.size_flatMap, Array.map_congr_left (f := fun a => a.data.size) (g := fun _ => n)
    (fun c hc => h c hc)]
  rw [← Array.sum_toList, Array.toList_map, List.map_const']
  simp [Nat.mul_comm]

/-- **A list made with `eraseDups` has no element twice.** By induction on the length, because the
    definition recurses on a filtered list. -/
theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup := by
  intro l
  induction h : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
      cases l with
      | nil => simp
      | cons a l =>
          rw [List.eraseDups_cons, List.nodup_cons]
          refine ⟨by simp, ih _ ?_ _ rfl⟩
          subst h
          exact Nat.lt_succ_of_le (List.length_filter_le _ _)

end Midfall.Proofs
