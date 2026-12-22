import Midfall.Proofs.Algebra.Field.Interpolation
import Midfall.Reference.Exec.Kzg.MultiOpen

/-!
# Midfall.Proofs.Algebra.Field.SetValue: the term of one point set of `f(x3)`

## Purpose
The multi-open argument's `f(x3)` is a sum over point sets, and each set's term is
`(q - R(x3)) / Π_j (x3 - p_j)`. The Reference computes the term by interpolating `R`; the contract
computes it from the inverses of `x3 - p_j` and of `Π_{k≠j} (p_j - p_k)`, all obtained from one
inversion. This file states the term once (`setVal`), says exactly when it exists (`Good`), and
proves that both ways compute it. No code, no words. Layer: algebra (SPEC §3), pure part.

## Main definitions
* `Good n p x`: the `n` points are distinct and `x` is none of them.
* `setVal n p e q x`: the term.
* `lbas n p j`, `invIn n p x i`: `Π_{k≠j} (p_j - p_k)`, and input `i` of the shared inversion.
* `refStep`: one step of the Reference's loop over the sets.

## Main statements
* `fEval_eq`: the Reference's `fEval` is the fold of `refStep` over the reversed list (`rfl`).
* `refStep_ok`, `refStep_bad`: **a set's step adds its term when `Good`, and fails otherwise.**
* `prod_ne_zero_iff_good`: the product given to the shared inversion is nonzero exactly when `Good`.
* `back_step`: the two products of the walk back are the inverse of one input and the inverse of the
  product of those before it.
* `barycentric`: **the contract's formula is the term.**

## Proof strategy
`refStep` through `interp_eval`. The contract's formula through Mathlib's barycentric form of the
interpolation (`Lagrange.eval_interpolate_not_at_node`), whose weights are `(lbas n p j)⁻¹`. Prefix
products by `Finset.prod_range_succ`.

## Assumptions
None.

## References
SPEC §8 (the multi-open family), §10; Rust `proofs/src/poly/kzg/mod.rs:471-482` (the Reference's
loop), `proofs/solidity-verifier/src/lowering/kzg/mod.rs:1285-1511` (the contract's).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra
open Midfall Midfall.Halo2

/-! ### The term, and when it exists -/

section Term
variable {F : Type} [Field F]

/-- **The points of a set are distinct, and `x` is none of them**: the condition under which every
    inverse of the term exists. `p 0 … p (n-1)` are the points. -/
def Good (n : Nat) (p : Nat → F) (x : F) : Prop :=
  (∀ j < n, x ≠ p j) ∧ ∀ j < n, ∀ k < n, j ≠ k → p j ≠ p k

/-- **The term of a set**: `(q - R(x)) / Π_j (x - p_j)`, where `R` is Lagrange's interpolation of
    the values `e_j` at the points `p_j` and `q` is the prover's evaluation. -/
noncomputable def setVal (n : Nat) (p e : Nat → F) (q x : F) : F :=
  (q - (Lagrange.interpolate (Finset.range n) p e).eval x) * (∏ j ∈ Finset.range n, (x - p j))⁻¹

/-- `lbasis_j`: `Π_{k≠j} (p_j - p_k)`. -/
def lbas (n : Nat) (p : Nat → F) (j : Nat) : F := ∏ k ∈ (Finset.range n).erase j, (p j - p k)

/-- Input `i` of the shared inversion: `x - p_0, …, x - p_{n-1}, lbasis_0, …, lbasis_{n-1}`. -/
def invIn (n : Nat) (p : Nat → F) (x : F) (i : Nat) : F :=
  if i < n then x - p i else lbas n p (i - n)

omit [Field F] in
/-- The point list has no repetition exactly when the points are pairwise distinct. -/
theorem nodup_points (n : Nat) (p : Nat → F) :
    ((List.range n).map p).Nodup ↔ ∀ j < n, ∀ k < n, j ≠ k → p j ≠ p k := by
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  simp only [List.mem_range]
  exact ⟨fun h j hj k hk hjk he => hjk (h j hj k hk he),
    fun h j hj k hk he => by_contra fun hjk => h j hj k hk hjk he⟩

/-- **The product given to the shared inversion is nonzero exactly when the set is good**: so the
    contract's one inversion fails exactly when the Reference does. -/
theorem prod_ne_zero_iff_good (n : Nat) (p : Nat → F) (x : F) :
    ∏ i ∈ Finset.range (2 * n), invIn n p x i ≠ 0 ↔ Good n p x := by
  rw [two_mul, Finset.prod_range_add, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.prod_ne_zero_iff]
  refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun j => ?_)
  · rw [Finset.mem_range]
    exact forall_congr' fun hj => by rw [invIn, ite_eq_left hj, sub_ne_zero]
  · rw [Finset.mem_range]
    refine forall_congr' fun hj => ?_
    rw [invIn, ite_eq_right (by omega), Nat.add_sub_cancel_left, lbas, Finset.prod_ne_zero_iff]
    exact ⟨fun h k hk hjk => sub_ne_zero.mp (h k (Finset.mem_erase.mpr
        ⟨hjk.symm, Finset.mem_range.mpr hk⟩)),
      fun h k hk => sub_ne_zero.mpr (h k (Finset.mem_range.mp (Finset.mem_of_mem_erase hk))
        (Finset.ne_of_mem_erase hk).symm)⟩

/-- **One step of the walk back.** With `bq = (a_0 ⋯ a_{i+1})⁻¹` and the prefix product
    `bp_i = a_0 ⋯ a_i`: `bq · bp_i` is the inverse of `a_{i+1}`, and `bq · a_{i+1}` is the inverse
    of `bp_i`. Hypothesis: the inputs are nonzero. -/
theorem back_step (a : Nat → F) (i : Nat) (h : ∏ k ∈ Finset.range (i + 2), a k ≠ 0) :
    (∏ k ∈ Finset.range (i + 2), a k)⁻¹ * ∏ k ∈ Finset.range (i + 1), a k = (a (i + 1))⁻¹ ∧
    (∏ k ∈ Finset.range (i + 2), a k)⁻¹ * a (i + 1) = (∏ k ∈ Finset.range (i + 1), a k)⁻¹ := by
  rw [Finset.prod_range_succ] at h ⊢
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
  constructor <;> field_simp

/-- **The contract's formula is the term**: `q Π_j dx_j⁻¹ - Σ_j e_j dx_j⁻¹ lbasis_j⁻¹`. -/
theorem barycentric (n : Nat) (p e : Nat → F) (q x : F) (h : Good n p x) :
    q * ∏ j ∈ Finset.range n, (x - p j)⁻¹ -
      ∑ j ∈ Finset.range n, e j * (x - p j)⁻¹ * (lbas n p j)⁻¹ = setVal n p e q x := by
  have hx : ∀ j ∈ Finset.range n, x ≠ p j := fun j hj => h.1 j (Finset.mem_range.mp hj)
  have hd : ∏ j ∈ Finset.range n, (x - p j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hx j hj)
  rw [setVal, Lagrange.eval_interpolate_not_at_node e hx, Lagrange.eval_nodal, sub_mul,
    Finset.prod_inv_distrib, mul_right_comm, mul_inv_cancel₀ hd, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Lagrange.nodalWeight, Finset.prod_inv_distrib, lbas]; ring

/-- The term of a set of one point. -/
theorem setVal_one (p e : Nat → F) (q x : F) :
    setVal 1 p e q x = (q - e 0) * (x - p 0)⁻¹ := by
  simp [setVal]

/-- A set of one point is good when `x` is not the point. -/
theorem good_one (p : Nat → F) (x : F) : Good 1 p x ↔ x - p 0 ≠ 0 := by
  simp only [Good, Nat.lt_one_iff, sub_ne_zero]
  exact ⟨fun h => h.1 0 rfl, fun h => ⟨fun j hj => hj ▸ h, fun j hj k hk hjk => by omega⟩⟩

end Term

/-! ### The Reference's loop -/

section Reference
variable {pr : ℕ} [Fact (Nat.Prime pr)]

/-- One step of the Reference's loop over the point sets (`Midfall.Halo2.MultiPrepare.fEval`):
    the accumulator times `x2`, plus the set's term. -/
def refStep (x2 x3 acc : Fr pr) : (Array (Fr pr) × Array (Fr pr)) × Fr pr → Except Fault (Fr pr) :=
  fun ((points, evals), proofEval) => do
    let rPoly ← lagrangeInterpolate points evals
    let rEval ← evalPolynomial numThreads rPoly x3
    let den := points.foldl (init := 1) fun a p => a * (x3 - p)
    match invert den with
    | none => throw (Fault.panic "proofs/src/poly/kzg/mod.rs:479")
    | some denInv => pure (acc * x2 + (proofEval - rEval) * denInv)

/-- **The Reference's `fEval` is the fold of `refStep`**, from 0, over the sets in reverse. -/
theorem fEval_eq (pointSets qEvalSets : Array (Array (Fr pr))) (qs : List (Fr pr))
    (x2 x3 : Fr pr) : MultiPrepare.fEval pointSets qEvalSets qs x2 x3 =
      ((pointSets.toList.zip qEvalSets.toList).zip qs).reverse.foldlM (refStep x2 x3) 0 := rfl

/-- The Reference's denominator is the product of the differences. -/
theorem den_eq (n : Nat) (p : Nat → Fr pr) (x : Fr pr) :
    ((List.range n).map p).toArray.foldl (fun a p => a * (x - p)) 1 =
      ∏ j ∈ Finset.range n, (x - p j) := by
  rw [List.foldl_toArray, List.foldl_map, foldl_mul_prod (fun j => x - p j), one_mul,
    ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]

/-- **A good set's step adds its term** to `acc · x2`.

    Hypotheses: `hn`, the set is not empty; `h`, its points are distinct and `x3` is none of them.
    Used by the block's meaning (`refStep_set`). -/
theorem refStep_ok (n : Nat) (hn : 0 < n) (p e : Nat → Fr pr) (q x2 x3 acc : Fr pr)
    (h : Good n p x3) :
    refStep x2 x3 acc ((((List.range n).map p).toArray, ((List.range n).map e).toArray), q) =
      .ok (acc * x2 + setVal n p e q x3) := by
  obtain ⟨c, h1, h2⟩ := interp_eval n hn p e x3 ((nodup_points n p).mpr h.2)
  have hd : ∏ j ∈ Finset.range n, (x3 - p j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (h.1 j (Finset.mem_range.mp hj))
  simp only [refStep, numThreads, h1, h2, den_eq, invert, hd, bind, Except.bind, pure, Except.pure,
    ite_false, setVal]

/-- **A set that is not good makes the Reference fail**: with a repeated point the interpolation
    panics (`arithmetic.rs:177`); with `x3` a point of the set the denominator has no inverse
    (`kzg/mod.rs:479`). -/
theorem refStep_bad (n : Nat) (hn : 0 < n) (p e : Nat → Fr pr) (q x2 x3 acc : Fr pr)
    (h : ¬ Good n p x3) : ∃ f,
    refStep x2 x3 acc ((((List.range n).map p).toArray, ((List.range n).map e).toArray), q) =
      .error f := by
  by_cases hp : ((List.range n).map p).Nodup
  · obtain ⟨c, h1, h2⟩ := interp_eval n hn p e x3 hp
    have hx : ∃ j < n, x3 = p j := by
      by_contra hc
      exact h ⟨fun j hj he => hc ⟨j, hj, he⟩, (nodup_points n p).mp hp⟩
    obtain ⟨j, hj, he⟩ := hx
    have hd : ∏ j ∈ Finset.range n, (x3 - p j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hj) (sub_eq_zero.mpr he)
    exact ⟨_, by simp only [refStep, numThreads, h1, h2, den_eq, invert, hd, bind, Except.bind,
      ite_true]; rfl⟩
  · obtain ⟨f, hf⟩ := interp_dup n p e hp
    exact ⟨f, by simp only [refStep, hf, bind, Except.bind]⟩

end Reference

end Midfall.Proofs.Algebra
