import Mathlib.LinearAlgebra.Lagrange
import Midfall.Reference.Exec.Arith

/-!
# Midfall.Proofs.Algebra.Field.Interpolation: the Reference's interpolation is Lagrange's

## Purpose
The Reference verifier ports Rust's `lagrange_interpolate` step by step: it inverts all the
denominators in one batch, multiplies out one coefficient list per point and adds them up. This file
proves that the coefficients it returns, evaluated by its `evalPolynomial`, give the value of
Mathlib's `Lagrange.interpolate`. No code, no words: only the Reference's functions over a field.
Layer: algebra (SPEC §3), pure part.

## Main definitions
* `hev x l`: the value at `x` of the polynomial with coefficients `l`, constant term first.
* `others n j`: the indices below `n` other than `j`, in order.

## Main statements
* `batchInvert_eq`: Rust's batched inversion gives the inverse of every entry (0 for 0).
* `interp_eval`: **for distinct points, `lagrangeInterpolate` succeeds, and its result evaluates to
  Lagrange's interpolation.**
* `interp_dup`: with a repeated point it fails.
* `foldl_mul_prod`: a running product is a product; used by the block's accumulators too.

## Proof strategy
Each loop of the port by induction on its list, with an invariant on the value at `x` of the
coefficients (`hev`), never on the coefficients themselves: `lagrangeStep` multiplies the value by
`(x - x_k) d_k` (`hev_step`), the outer loop adds `e_j` times a product (`go_eval`). The products
are then Mathlib's basis polynomials at `x`.

## Assumptions
None.

## References
SPEC §10; Rust `proofs/src/utils/arithmetic.rs:172-226`, ff `src/batch.rs:33-54`; the port
`Midfall.Reference.Exec.Arith`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra
open Midfall Midfall.Halo2

variable {F : Type}

/-! ### Batched inversion -/

/-- The batched inversion's two passes, for any start `c ≠ 0` of the running product: the backward
    pass over what the forward pass recorded gives `c⁻¹` and the inverses. Used by
    `batchInvert_eq`. -/
theorem batch_passes [Field F] [DecidableEq F] : ∀ (l : List F) (c : F) (t : List (F × F)),
    c ≠ 0 → ∃ T,
    (l.foldl (fun (st : F × List (F × F)) p =>
      ((if p = 0 then st.1 else st.1 * p), st.2 ++ [(st.1, p)])) (c, t)).2 = t ++ T ∧
    T.foldr (fun (q : F × F) (st : F × List F) =>
      ((if q.2 = 0 then st.1 else st.1 * q.2), (if q.2 = 0 then q.2 else q.1 * st.1) :: st.2))
      ((l.foldl (fun (st : F × List (F × F)) p =>
        ((if p = 0 then st.1 else st.1 * p), st.2 ++ [(st.1, p)])) (c, t)).1⁻¹, []) =
      (c⁻¹, l.map (·⁻¹))
  | [], c, t, _ => ⟨[], by simp, by simp⟩
  | p :: l, c, t, hc => by
      by_cases hp : p = 0
      · obtain ⟨T, h1, h2⟩ := batch_passes l c (t ++ [(c, p)]) hc
        refine ⟨(c, p) :: T, ?_, ?_⟩ <;> simp only [List.foldl_cons, hp, ite_true] at *
        · rw [h1]; simp
        · rw [List.foldr_cons, h2]; simp
      · obtain ⟨T, h1, h2⟩ := batch_passes l (c * p) (t ++ [(c, p)]) (mul_ne_zero hc hp)
        refine ⟨(c, p) :: T, ?_, ?_⟩ <;> simp only [List.foldl_cons, ite_eq_right hp] at *
        · rw [h1]; simp
        · rw [List.foldr_cons, h2]
          simp only [ite_eq_right hp, List.map_cons, Prod.mk.injEq, List.cons.injEq, and_true]
          constructor <;> field_simp

/-- **Rust's batched inversion inverts every entry**; 0 stays 0, which is the field's `0⁻¹`. -/
theorem batchInvert_eq [Field F] [DecidableEq F] (xs : Array F) :
    (batchInvert xs).1.toList = xs.toList.map (·⁻¹) := by
  obtain ⟨T, h1, h2⟩ := batch_passes xs.toList 1 [] one_ne_zero
  simp only [batchInvert]
  rw [h1, List.nil_append]
  exact congrArg Prod.snd h2

/-- Cutting the flat list back into its pieces. -/
theorem reshape_map (f : F → F) : ∀ ds : List (List F),
    lagrangeReshape ds ((ds.flatMap id).map f) = ds.map (·.map f)
  | [] => rfl
  | d :: ds => by
      have h := reshape_map f ds
      simp only [lagrangeReshape, List.flatMap_cons, id, List.map_append, List.splitAt_eq,
        List.map_cons, List.cons.injEq]
      constructor
      · rw [List.take_left' (by simp)]
      · rw [List.drop_left' (by simp)]; exact h

/-! ### Coefficient lists by their value -/

/-- The value at `x` of the polynomial with coefficients `l`, constant term first. -/
def hev [Field F] (x : F) (l : List F) : F := l.foldr (fun c acc => acc * x + c) 0

/-- The Reference's `evaluate` is `hev`. -/
theorem evaluate_eq [Field F] (c : Array F) (x : F) : evaluate c x = hev x c.toList := by
  rw [evaluate, List.foldl_reverse]; rfl

/-- **One factor**: `lagrangeStep` multiplies the value by `(x - y) d` (`b` is the coefficient
    shifted in; 0 at the start). -/
theorem hev_step [Field F] (x y d : F) : ∀ (t : List F) (b : F),
    hev x (List.zipWith (fun a b => a * (-d * y) + b * d) (t ++ [0]) (b :: t)) =
      hev x t * ((x - y) * d) + b * d
  | [], b => by simp [hev]
  | c :: t, b => by
      have h := hev_step x y d t c
      simp only [hev, List.cons_append, List.zipWith_cons_cons, List.foldr_cons] at h ⊢
      rw [h]; ring

/-- The inner loop over the factors `(y_k, d_k)`, `k ∈ l`: the value is multiplied by every
    `(x - y_k) d_k`, and each list is one longer than the one before. -/
theorem steps_eval [Field F] (x : F) (y d : Nat → F) : ∀ (l : List Nat) (t u : List F),
    t.length = u.length + 1 →
    let r := (l.map fun k => (y k, d k)).foldl
      (fun (st : List F × List F) pair => (lagrangeStep st.1 pair.1 pair.2, st.1)) (t, u)
    hev x r.1 = hev x t * (l.map fun k => (x - y k) * d k).prod ∧
      r.1.length = t.length + l.length ∧ r.1.length = r.2.length + 1
  | [], t, u, h => by simpa using h
  | k :: l, t, u, h => by
      have hl : (lagrangeStep t (y k) (d k)).length = t.length + 1 := by simp [lagrangeStep]
      obtain ⟨h1, h2, h3⟩ := steps_eval x y d l (lagrangeStep t (y k) (d k)) t hl
      refine ⟨?_, ?_, h3⟩
      · simp only [List.map_cons, List.foldl_cons, List.prod_cons] at h1 ⊢
        rw [h1, lagrangeStep, hev_step]; ring
      · simp only [List.map_cons, List.foldl_cons, List.length_cons] at h2 ⊢; omega

/-- Adding `e` times one list to another. -/
theorem hev_add [Field F] (x e : F) : ∀ s t : List F, s.length = t.length →
    hev x (List.zipWith (fun a b => a + b * e) s t) = hev x s + hev x t * e
  | [], [], _ => by simp [hev]
  | a :: s, b :: t, h => by
      have h := hev_add x e s t (by simpa using h)
      simp only [hev, List.zipWith_cons_cons, List.foldr_cons] at h ⊢
      rw [h]; ring

/-- The indices below `n` other than `j`, in order: the order of both the code's and Rust's inner
    loops. -/
def others (n j : Nat) : List Nat := (List.range n).filter fun k => k ≠ j

/-- There are `n - 1` of them. -/
theorem others_length {n j : Nat} (h : j < n) : (others n j).length = n - 1 := by
  have := List.length_erase_of_mem (List.mem_range.mpr h)
  rw [List.nodup_range.erase_eq_filter] at this
  simpa [others, bne, beq_eq_decide] using this

/-- A product over them is a product over the set without `j`. -/
theorem others_prod [Field F] {n j : Nat} (f : Nat → F) :
    ((others n j).map f).prod = ∏ k ∈ (Finset.range n).erase j, f k := by
  rw [others, ← List.prod_toFinset f (List.nodup_range.filter _)]
  congr 1; ext k; simp [and_comm]

/-- A running product is the start times the product of the factors. -/
theorem foldl_mul_prod [Field F] (f : Nat → F) : ∀ (l : List Nat) (c : F),
    l.foldl (fun c k => c * f k) c = c * (l.map f).prod
  | [], c => by simp
  | k :: l, c => by
      rw [List.foldl_cons, foldl_mul_prod f l, List.map_cons, List.prod_cons, mul_assoc]

/-! ### The interpolation -/

/-- The outer loop over the points `j ∈ J`: the value grows by `e_j` times the product of the
    factors of `j`. `p` gives the points, `d j k` the inverted denominators. -/
theorem go_eval [Field F] [DecidableEq F] (points : Array F) (n : Nat) (hn : 0 < n) (x : F)
    (p e : Nat → F) (d : Nat → Nat → F) (hp : ∀ k < n, points.getD k 0 = p k) :
    ∀ (J : List Nat) (f : Array F),
    (∀ j ∈ J, j < n) → f.size = n → ∃ g : Array F, g.size = n ∧
      lagrangeGo points n f (J.map fun j => (j, (others n j).map (d j), e j)) = .ok g ∧
      hev x g.toList = hev x f.toList +
        (J.map fun j => ((others n j).map fun k => (x - p k) * d j k).prod * e j).sum
  | [], f, _, hf => ⟨f, hf, by simp [lagrangeGo], by simp⟩
  | j :: J, f, hJ, hf => by
      have hj : j < n := hJ j (by simp)
      have hx : (((List.range n).filter fun k => k ≠ j).map fun k => points.getD k 0) =
          (others n j).map p :=
        List.map_congr_left fun k hk => hp k (List.mem_range.mp (List.mem_filter.mp hk).1)
      obtain ⟨h1, h2, h3⟩ := steps_eval x p (d j) (others n j) [1] [] rfl
      rw [others_length hj] at h2
      have h2' := h2.trans (show [(1 : F)].length + (n - 1) = n by simp; omega)
      rw [List.map_cons, lagrangeGo, hx, List.zip_map']
      generalize ((others n j).map fun k => (p k, d j k)).foldl
        (fun (st : List F × List F) pair => (lagrangeStep st.1 pair.1 pair.2, st.1)) ([1], []) = r
        at h1 h2' h3
      have h3' : r.2.length = n - 1 := by omega
      obtain ⟨g, hg, hgo, hv⟩ := go_eval points n hn x p e d hp J
        (List.zipWith (fun f t => f + t * e j) f.toList r.1).toArray
        (fun i hi => hJ i (by simp [hi])) (by simp [hf, h2'])
      refine ⟨g, hg, ?_, ?_⟩
      · simpa [h2', h3', bind, Except.bind, pure, Except.pure] using hgo
      · rw [hv, hev_add _ _ _ _ (by simp [hf, h2']), h1]
        simp [hev, add_assoc]

/-- The Reference's `evalPolynomial` on one thread is `hev`. -/
theorem evalPolynomial_one [Field F] [DecidableEq F] (c : Array F) (x : F) (h : 0 < c.size) :
    evalPolynomial 1 c x = .ok (hev x c.toList) := by
  have h1 : divCeil c.size 1 = c.size := by simp [divCeil]
  have h2 : divCeil c.size c.size = 1 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have h3 : ¬ c.size * 2 < 1 := by omega
  have h4 : powVartime x 0 = 1 := by simp [powVartime, Nat.toDigits, Nat.toDigitsCore]
  have h5 : c.toList.take c.size = c.toList := List.take_of_length_le (by simp)
  simp [evalPolynomial, h1, h2, h3, h4, h5, evaluate_eq, pure, Except.pure]

/-- Rust's test for a repeated point. -/
theorem dup_iff [DecidableEq F] (l : List F) :
    (l.any fun x => (l.erase x).contains x) = true ↔ ¬ l.Nodup := by
  rw [List.nodup_iff_count_le_one]
  simp only [List.any_eq_true, List.contains_iff_mem, not_forall, not_le]
  constructor
  · rintro ⟨x, _, h⟩
    have := List.count_pos_iff.mpr h
    rw [List.count_erase_self] at this
    exact ⟨x, by omega⟩
  · rintro ⟨x, h⟩
    refine ⟨x, List.count_pos_iff.mp (by omega), List.count_pos_iff.mp ?_⟩
    rw [List.count_erase_self]; omega

/-- **The Reference's interpolation is Lagrange's.** For `n > 0` distinct points `p 0 … p (n-1)`
    with the values `e 0 … e (n-1)`, `lagrangeInterpolate` returns coefficients, and evaluating them
    at `x` as the Reference does gives the value at `x` of Mathlib's interpolation polynomial.

    Hypotheses: `hn`; `hd`, the points are distinct (otherwise it fails, `interp_dup`).

    Used by `refStep_ok` (`Field/SetValue.lean`). -/
theorem interp_eval [Field F] [DecidableEq F] (n : Nat) (hn : 0 < n) (p e : Nat → F) (x : F)
    (hd : ((List.range n).map p).Nodup) : ∃ c : Array F,
    lagrangeInterpolate ((List.range n).map p).toArray ((List.range n).map e).toArray = .ok c ∧
      evalPolynomial 1 c x = .ok ((Lagrange.interpolate (Finset.range n) p e).eval x) := by
  -- Strategy: pass the size and repetition tests; one point is a constant; otherwise the
  -- denominators are inverted (`batchInvert_eq`, `reshape_map`), the loop is `go_eval` from the
  -- zero list, and its sum of products is the interpolation polynomial's value.
  have hdup : (((List.range n).map p).any fun x => (((List.range n).map p).erase x).contains x)
      = false := by
    rw [Bool.eq_false_iff, Ne, dup_iff, not_not]; exact hd
  have hget : ∀ k < n, ((List.range n).map p).toArray.getD k 0 = p k := fun k hk => by simp [hk]
  by_cases h1 : n = 1
  · subst h1
    refine ⟨#[e 0], ?_, ?_⟩
    · simp [lagrangeInterpolate, pure, Except.pure]
    · rw [evalPolynomial_one _ _ (by simp)]
      simp [hev, Finset.range_one]
  · have hden : ((List.range n).map fun j => ((List.range n).filter fun k => k ≠ j).map fun k =>
        ((List.range n).map p).toArray.getD j 0 - ((List.range n).map p).toArray.getD k 0) =
        (List.range n).map fun j => (others n j).map fun k => p j - p k :=
      List.map_congr_left fun j hj => List.map_congr_left fun k hk => by
        rw [hget j (List.mem_range.mp hj), hget k (List.mem_range.mp (List.mem_filter.mp hk).1)]
    obtain ⟨g, hg, hgo, hv⟩ := go_eval ((List.range n).map p).toArray n hn x p e
      (fun j k => (p j - p k)⁻¹) hget (List.range n) (List.replicate n 0).toArray
      (fun j hj => List.mem_range.mp hj) (by simp)
    refine ⟨g, ?_, ?_⟩
    · have hs : ∀ f : Nat → F, ((List.range n).map f).toArray.size = n := fun f => by simp
      have hz : ∀ (α β : Type) (f : Nat → α) (g : Nat → β),
          ((List.range n).map f).zip ((List.range n).map g) =
            (List.range n).map fun j => (f j, g j) :=
        fun _ _ f g => List.zip_map' ..
      have hz' := hz Nat (List F) id fun j => (others n j).map fun k => (p j - p k)⁻¹
      rw [List.map_id] at hz'
      simp only [lagrangeInterpolate, hs, hden]
      simp only [batchInvert_eq, reshape_map, List.map_map, Function.comp_def, hz', hz, hdup, id,
        beq_self_eq_true, beq_eq_false_iff_ne.mpr h1]
      exact hgo
    · rw [evalPolynomial_one _ _ (by omega), hv]
      have h0 : hev x (List.replicate n 0) = 0 := by
        clear * -
        induction n with
        | zero => rfl
        | succ n ih => rw [hev] at ih; simp [hev, List.replicate_succ, ih]
      rw [h0, zero_add, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
        ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [others_prod, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
      rw [mul_comm]
      exact congrArg _ (Finset.prod_congr rfl fun k _ => mul_comm _ _)

/-- **A repeated point makes the Reference's interpolation fail**, as Rust's panic at
    `arithmetic.rs:177`. -/
theorem interp_dup [Field F] [DecidableEq F] (n : Nat) (p e : Nat → F)
    (hd : ¬ ((List.range n).map p).Nodup) :
    ∃ f, lagrangeInterpolate ((List.range n).map p).toArray ((List.range n).map e).toArray =
      .error f := by
  have h := (dup_iff _).mpr hd
  exact ⟨Fault.panic "proofs/src/utils/arithmetic.rs:177", by
    simp only [lagrangeInterpolate, h]
    simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]⟩

end Midfall.Proofs.Algebra
