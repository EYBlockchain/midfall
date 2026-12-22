/- Trial 2. The Rust function is the unchanged `compute_inner_product`
   (`proofs/src/utils/arithmetic.rs:81-91`).

   Main result: `compute_inner_product_same`: the translated function and the port's
   `computeInnerProduct` give the same sum, or both fail (the lengths differ).

   How it is proved: the loop is a left fold over the pairs (`inner_loop`, induction over the first
   list); each step uses one lemma about the iterator of a slice. -/
import Proto.Rel
open Aeneas Aeneas.Std Result ControlFlow Error
open Extracted
namespace Proto
open Midfall Midfall.Halo2
variable {p : ℕ} [Fact (Nat.Prime p)]

/-- The next element of a slice iterator, by the elements that are left. -/
theorem next_cons {α : Type} {it : core.slice.iter.Iter α} {x : α} {xs : List α}
    (h : it.slice.val.drop it.i = x :: xs) :
    core.slice.iter.IteratorSliceIter.next it = ok (some x, { it with i := it.i + 1 }) ∧
      it.slice.val.drop (it.i + 1) = xs := by
  have hi : it.i < it.slice.val.length := by
    by_contra hc; rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
  rw [List.drop_eq_getElem_cons hi] at h
  obtain ⟨rfl, rfl⟩ := List.cons.inj h
  refine ⟨?_, rfl⟩
  unfold core.slice.iter.IteratorSliceIter.next
  simp [hi]
  rfl

/-- At the end there is no next element. -/
theorem next_nil {α : Type} {it : core.slice.iter.Iter α} (h : it.slice.val.drop it.i = []) :
    core.slice.iter.IteratorSliceIter.next it = ok (none, it) := by
  have : ¬ it.i < it.slice.val.length := by simpa using h
  unfold core.slice.iter.IteratorSliceIter.next
  simp [this]

attribute [local simp] core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next

/-- The loop is a left fold over the pairs. -/
theorem inner_loop (xs ys : List (Fr p)) : ∀ (i j : core.slice.iter.Iter (Fr p)) (acc : Fr p),
    i.slice.val.drop i.i = xs → j.slice.val.drop j.i = ys →
    utils.arithmetic.compute_inner_product_loop (frField p) ⟨i, j⟩ acc =
      ok ((List.zip xs ys).foldl (fun acc (x, y) => acc + x * y) acc) := by
  induction xs generalizing ys with
  | nil =>
    intro i j acc hx hy
    exact loop_done (by simp [utils.arithmetic.compute_inner_product_loop.body, next_nil hx])
  | cons x xs ih =>
    intro i j acc hx hy
    obtain ⟨hn, hx'⟩ := next_cons hx
    cases ys with
    | nil =>
      exact loop_done (by
        simp [utils.arithmetic.compute_inner_product_loop.body, hn, next_nil hy])
    | cons y ys =>
      obtain ⟨hm, hy'⟩ := next_cons hy
      refine (loop_cont ?_).trans (ih ys { i with i := i.i + 1 } { j with i := j.i + 1 }
        (acc + x * y) hx' hy')
      simp [utils.arithmetic.compute_inner_product_loop.body, hn, hm]

/-- **The Rust function, translated, and the port agree**: on every pair of slices both give the
    same sum, or both fail. -/
theorem compute_inner_product_same (a b : Slice (Fr p)) :
    SameV (· = ·) (utils.arithmetic.compute_inner_product (frField p) a b)
      (computeInnerProduct a.val.toArray b.val.toArray) := by
  unfold utils.arithmetic.compute_inner_product computeInnerProduct
  by_cases h : a.val.length = b.val.length
  · simp [SameV, massert, len_eq, h, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default]
    exact inner_loop a.val b.val ⟨a, 0⟩ ⟨b, 0⟩ 0 rfl rfl
  · simp [SameV, massert, h]
    trivial
#print axioms compute_inner_product_same
end Proto
