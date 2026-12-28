import MidfallSecurity.Abstract.Run
import Midfall.Proofs.Algebra.Field.Interpolation

/-!
# Row M2 of T1: the Reference's Lagrange values are the own formula (layer A)

* What this file is: `lagrangeTriple_eq`: the Reference's `lagrangeTriple` at `x^n` is
  `Formulas.lagrangeOf`.
* What it is for: field `lagrange` of `Abs.AcceptsZS` and, inside `identities_eq`, the
  Lagrange values the identities use.
* Where it sits: imports `Abstract/Run` and the main package's `Proofs/Algebra/Field/Interpolation`
  (for `batchInvert_eq`); used by `Abstract/RowIdentities`, `Abstract/Refinement`.
* Main declarations: `lagrangeTriple_eq`; helpers `rotateOmega_value_eq`, `lIRange_eq_lag`,
  `listSum_range_eq`, `range_cast_eq`.
* How to read it: the Reference computes `L_r(x) = ω^r·((x^n − 1)·w)·(x − ω^r)^{−1}` with a batched
  inversion (`lIRange`); the own formula writes the same with Lean's `⁻¹` (`0⁻¹ = 0`).
* What it does not do: assume `DomainOk`: both sides read the key's domain record.
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Proofs.Algebra.Stages

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The Reference's rotation is multiplication by the own `omegaPow`**: `rotateOmega v r` is
    `v · ω^r` with `ω^r` read from the record's `omega` (`r ≥ 0`) or `omegaInv` (`r < 0`), which is
    `Formulas.omegaPow`. Used by `lIRange_eq_lag`. Proof: unfold both, `powVartime_eq`. -/
theorem rotateOmega_value_eq (d : EvaluationDomain (Fr p)) (v : Fr p) (r : Int) :
    d.rotateOmega v (Rotation.value r) = v * Formulas.omegaPow d r := by
  unfold EvaluationDomain.rotateOmega Formulas.omegaPow EvaluationDomain.getOmega
    EvaluationDomain.getOmegaInv
  show (if 0 ≤ r then _ else _) = _
  split <;> simp [Midfall.Proofs.powVartime_eq, Rotation.int]

/-- **The Reference's list of Lagrange values is the own `lag`, rotation by rotation**, for any
    domain record and any `x`, at `xn = x^n`. The batched inversion leaves a zero entry at zero,
    which is Lean's `0⁻¹`, so no condition on `x` is needed. Used by `lagrangeTriple_eq`.
    Proof: `batchInvert_eq` (the main package's, `Proofs/Algebra/Field/Interpolation`) turns the
    batch into `(x − ω^r)⁻¹` entry by entry, `rotateOmega_value_eq` both rotations, then `ring`. -/
theorem lIRange_eq_lag (d : EvaluationDomain (Fr p)) (x : Fr p) (rs : List Int) :
    (d.lIRange x (x ^ d.n) rs).toList = rs.map (Formulas.lag d x) := by
  unfold EvaluationDomain.lIRange
  simp only [Midfall.Proofs.Algebra.batchInvert_eq, rotateOmega_value_eq, one_mul, List.map_map,
    List.zipWith_map_left, List.zipWith_self, Function.comp_def]
  refine List.map_congr_left fun r _ => ?_
  unfold Formulas.lag
  ring

/-- A sum over `List.range` is the `Finset` sum over `range` (here in `Fr p`, for the blinding
    sum of `lagrangeTriple_eq`). Proof: induction on `b`. -/
theorem listSum_range_eq (b : ℕ) (f : ℕ → Fr p) :
    ((List.range b).map f).sum = ∑ j ∈ Finset.range b, f j := by
  -- Induction on the length.
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The list of rotations of `lagrangeTriple` is written in the list monad
    (`do let a ← List.range n; pure (a : ℤ)`); it is the map of the cast. Used by
    `lagrangeTriple_eq`. -/
theorem range_cast_eq (n : ℕ) :
    (do let a ← List.range n; pure (a : ℤ)) = (List.range n).map fun a : ℕ => (a : ℤ) :=
  List.flatMap_pure_eq_map _ _

/-- **M2. In words.** For any key whose blinding factors compute (to `b`), the Reference's
    Lagrange triple at `x` and `x^n` is the own formula `lagrangeOf`.
    **Hypotheses.** `hb`. **Does not say** anything for `xn ≠ x^n` (the run's `xn` is
    `x^(n−1)·x`, which is `x^n` for `n ≥ 1`, `TraceKey.rows`).
    **Proof.** Unfold `lagrangeTriple`; `lIRange_eq_lag` gives its list as `lag` at the
    rotations `−(b+1), …, 0`; read off its size, its entries `0` and `b + 1`, and its slice
    `1, …, b`, which is the own blinding sum in the reverse order (`Finset.sum_range_reflect`). -/
theorem lagrangeTriple_eq (vk : VerifyingKey (Fr p) G₁) (x : Fr p) (b : ℕ)
    (hb : vk.cs.blindingFactors = .ok b) :
    lagrangeTriple vk x (x ^ vk.n) = .ok (Formulas.lagrangeOf vk.domain b x) := by
  -- 1. Unfold; the list of values `L` is `lag` at the rotations (`lIRange_eq_lag`).
  -- 2. Its size is `b + 2`, its entries are `lag (−(b+1) + i)`.
  -- 3. The slice `1, …, b` sums to the own blinding sum, reversed.
  -- 4. Read off the three fields.
  -- Step 1.
  unfold lagrangeTriple VerifyingKey.n
  simp only [range_cast_eq, List.map_map, Function.comp_def]
  simp only [hb, bind, Except.bind]
  have hl := lIRange_eq_lag vk.domain x
    ((List.range (b + 2)).map fun i : ℕ => -((b + 1 : ℕ) : ℤ) + (i : ℤ))
  rw [List.map_map] at hl
  generalize vk.domain.lIRange x (x ^ vk.domain.n)
    ((List.range (b + 2)).map fun i : ℕ => -((b + 1 : ℕ) : ℤ) + (i : ℤ)) = L at hl ⊢
  -- Step 2.
  have hs : L.size = b + 2 := by rw [← Array.length_toList, hl]; simp
  have hg : ∀ i < b + 2, L[i]! = Formulas.lag vk.domain x (-((b + 1 : ℕ) : ℤ) + (i : ℤ)) := by
    intro i hi
    rw [getElem!_pos L i (by omega), ← Array.getElem_toList]
    simp only [hl, List.getElem_map, List.getElem_range, Function.comp_def]
  -- Step 3: entry `1 + j` is `lag (−(b − j))`, which is the own term `b − 1 − j`.
  have hm : ((L.toList.drop 1).take b).foldl (· + ·) 0 =
      ((List.range b).map fun j => Formulas.lag vk.domain x (-((j + 1 : ℕ) : ℤ))).sum := by
    rw [← List.sum_eq_foldl, hl, List.range_succ_eq_map, List.map_cons, List.drop_succ_cons,
      List.drop_zero, List.map_map, ← List.map_take, List.take_range,
      Nat.min_eq_left (Nat.le_succ _), listSum_range_eq, listSum_range_eq,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [Function.comp_apply]
    congr 1
    push_cast
    omega
  -- Step 4.
  simp only [hs, beq_self_eq_true, hg 0 (by omega), hg (b + 1) (by omega), hm, ite_true]
  unfold Formulas.lagrangeOf
  rw [Nat.cast_zero, add_zero, neg_add_cancel]
  rfl

end Midfall.Security.Abstract
