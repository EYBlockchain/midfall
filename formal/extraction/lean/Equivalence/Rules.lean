import Extracted

/-!
# Facts about Aeneas's library that the equivalence proofs use

Each is an equation for one library call, under the hypothesis that makes it succeed: the next item of a
`usize` range, and a push that stays below the size limit. Aeneas's own lemmas state these as `⦃ ⦄` triples,
which say nothing when the call fails; the proofs here compare two programs, failures included, so they need
the call itself rewritten.
-/

namespace Midfall.Extraction

open Aeneas Aeneas.Std

/-- The next item of the `usize` range `i..n`, when `i < n`: `i`, and the range `i+1..n`. -/
theorem next_lt (i n : Usize) (h : i.val < n.val) :
    ∃ i' : Usize, i'.val = i.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := i, «end» := n } =
        .ok (some i, { start := i', «end» := n }) := by
  have hle : i.val < UScalar.max UScalarTy.Usize := by scalar_tac
  refine ⟨UScalar.ofNatCore (i.val + 1) (by scalar_tac), by simp, ?_⟩
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize, core.iter.range.UScalarStep,
    core.iter.range.UScalarStep.forward_checked, core.cmp.PartialOrdUsize, core.clone.CloneUsize,
    core.cmp.impls.PartialOrdUsize.lt, h, hle]

/-- The next item of the `usize` range `i..n`, when `n ≤ i`: none, and the range unchanged. -/
theorem next_ge (i n : Usize) (h : n.val ≤ i.val) :
      core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := i, «end» := n } =
        .ok (none, { start := i, «end» := n }) := by
  have : ¬ i.val < n.val := by omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize, core.iter.range.UScalarStep,
    core.cmp.PartialOrdUsize, core.clone.CloneUsize, core.cmp.impls.PartialOrdUsize.lt, this]

/-- A push onto a vector shorter than `usize::MAX` succeeds, with the item at the end. -/
theorem push_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.length < Usize.max) :
    ∃ v' : alloc.vec.Vec α, v'.val = v.val ++ [x] ∧ v.push x = .ok v' := by
  unfold alloc.vec.Vec.push
  have : v.val.length + 1 ≤ U32.max || v.val.length + 1 ≤ Usize.max := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; right; simp [alloc.vec.Vec.length] at h; omega
  simp only [this, ↓reduceDIte]
  exact ⟨_, by simp, rfl⟩

/-- A triple `m ⦃ v => P v ⦄` of Aeneas's library as an equation: `m` returns some `v`, and `P v`. A
    triple is false for a computation that fails or diverges (`spec_fail`, `spec_div`), so it says that `m`
    returns. -/
theorem spec_eq_ok {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ v, m = .ok v ∧ P v := by
  cases m with
  | ret r => exact ⟨r, rfl, (WP.spec_ok r).1 h⟩
  | vis i k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

/-- `x - y` on `usize`, when `y ≤ x`: it returns `x - y`. -/
theorem usize_sub_ok (x y : Usize) (h : y.val ≤ x.val) :
    ∃ z : Usize, (x - y : Result Usize) = .ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, -⟩ := spec_eq_ok (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hv⟩

/-- `x - y` on `usize`, when `x < y`: it panics (an overflow). -/
theorem usize_sub_fail (x y : Usize) (h : x.val < y.val) :
    (x - y : Result Usize) = .fail .integerOverflow := by
  change UScalar.sub x y = _
  simp [UScalar.sub, h]

/-- `x / y` on `usize`, when `y ≠ 0`: it returns `x / y`. -/
theorem usize_div_ok (x y : Usize) (h : y.val ≠ 0) :
    ∃ z : Usize, (x / y : Result Usize) = .ok z ∧ z.val = x.val / y.val :=
  UScalar.div_spec x h

/-- `x + y` on `usize`, when the sum fits: it returns `x + y`. -/
theorem usize_add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, (x + y : Result Usize) = .ok z ∧ z.val = x.val + y.val := by
  exact spec_eq_ok (UScalar.add_spec (x := x) (y := y) (by scalar_tac))

/-- A `usize` product that fits: the product. -/
theorem usize_mul_ok (x y : Usize) (h : x.val * y.val ≤ Usize.max) :
    ∃ z : Usize, (x * y : Result Usize) = .ok z ∧ z.val = x.val * y.val := by
  exact spec_eq_ok (UScalar.mul_spec (x := x) (y := y) (by scalar_tac))

/-- `core::cmp::min` on `usize`: the smaller. -/
theorem usize_min_ok (x y : Usize) :
    ∃ z : Usize, core.cmp.min core.cmp.OrdUsize x y = .ok z ∧ z.val = min x.val y.val := by
  simp only [core.cmp.min, liftFun2]
  unfold core.cmp.impls.OrdUsize.min
  by_cases h : y < x
  · exact ⟨y, by simp [h], by scalar_tac⟩
  · exact ⟨x, by simp [h], by scalar_tac⟩

/-- A cast of a `usize` to `u64` keeps its value: a `usize` has at most 64 bits. -/
theorem cast_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have h := x.hBounds
  have : UScalarTy.Usize.numBits ≤ 64 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  calc x.val < 2 ^ UScalarTy.Usize.numBits := by simpa using h
    _ ≤ 2 ^ UScalarTy.U64.numBits := Nat.pow_le_pow_right (by decide) (by simp [UScalarTy.numBits, this])

end Midfall.Extraction
