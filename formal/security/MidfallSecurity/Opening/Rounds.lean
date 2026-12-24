import MidfallSecurity.Opening.Pairing
import MidfallSecurity.Core.Count

/-!
# Opening.Rounds: the four challenges of the multi-point opening as counts, and the core theorem

* What this file is: the multi-open of `multiPrepare` (`Reference/Exec/Kzg/MultiOpen.lean`)
  written on polynomials (`Grouped`, R/05 §1.6, §7.2), the bad set of each of `x1 x2 x3 x4` as a
  function of what is fixed before it, its count (`AtMost`), the step lemma of each round, and the
  deterministic core `opening_core`: true claims, or a bad challenge, or `τ` a root.
* Where it sits: imports `Opening/Pairing`, `Core/Count`; consumed by layer F (assembly) and G.
* What it does not do: the link from the executable `buildQ`/`fEval`/`finalCom`/`vCalc` to these
  formulas (`Opening/Guard.lean`, R/05 §3.5 code lemmas 1-5); probability.
-/

set_option autoImplicit false

namespace Midfall.Security.Opening

open Polynomial Midfall Midfall.Halo2

variable {p : ℕ} [Fact (Nat.Prime p)]

local notation "𝔽" => Fr p

/-- **The grouped opening statement**: `m` point sets; in set `i`, `n i` polynomials with claimed
    values at the points of the set. Fixed before `x1`. -/
structure Grouped (p : ℕ) [Fact (Nat.Prime p)] where
  m : ℕ
  pts : Fin m → Finset (Fr p)
  n : Fin m → ℕ
  poly : (i : Fin m) → Fin (n i) → (Fr p)[X]
  val : (i : Fin m) → Fin (n i) → Fr p → Fr p

namespace Grouped

variable (Γ : Grouped p)

/-- Every claim is true: each claimed value is the evaluation of its polynomial. -/
def ClaimsTrue : Prop := ∀ i j, ∀ z ∈ Γ.pts i, (Γ.poly i j).eval z = Γ.val i j z

/-- All evaluation points `T = ⋃ S_i`. -/
def allPts : Finset 𝔽 := Finset.univ.biUnion Γ.pts

/-- The vanishing polynomial of a finite set. -/
noncomputable def vanish (s : Finset 𝔽) : 𝔽[X] := ∏ z ∈ s, (X - C z)

/-- `q_i = Σ_j c1_j · P_{i,j}`, with `c1 = w1 j` the `x1` weights. -/
noncomputable def q (w1 : ℕ → 𝔽) (i : Fin Γ.m) : 𝔽[X] := ∑ j : Fin (Γ.n i), C (w1 j) * Γ.poly i j

/-- `r_i`: interpolant on `S_i` of the batched claimed values. -/
noncomputable def r (w1 : ℕ → 𝔽) (i : Fin Γ.m) : 𝔽[X] :=
  Lagrange.interpolate (Γ.pts i) id (fun z => ∑ j : Fin (Γ.n i), w1 j * Γ.val i j z)

/-- `f_eval = Σ_i x2^i (u_i − r_i(x3)) / Z_i(x3)` (`MultiPrepare.fEval`, Horner over the reversed
    list). -/
noncomputable def fEval (w1 : ℕ → 𝔽) (x2 x3 : 𝔽) (u : Fin Γ.m → 𝔽) : 𝔽 :=
  ∑ i : Fin Γ.m, x2 ^ (i : ℕ) * (u i - (Γ.r w1 i).eval x3) / (vanish (Γ.pts i)).eval x3

/-- `G = f·Z_T − Σ_i x2^i (q_i − r_i) Z_{T∖S_i}` (R/05 §3.5, E3). -/
noncomputable def G (w1 : ℕ → 𝔽) (x2 : 𝔽) (f : 𝔽[X]) : 𝔽[X] :=
  f * vanish Γ.allPts -
    ∑ i : Fin Γ.m, C (x2 ^ (i : ℕ)) * (Γ.q w1 i - Γ.r w1 i) * vanish (Γ.allPts \ Γ.pts i)

/-- `Fin = Σ_{i<m} c4_i q_i + c4_m f`. -/
noncomputable def fin (w1 w4 : ℕ → 𝔽) (f : 𝔽[X]) : 𝔽[X] :=
  ∑ i : Fin Γ.m, C (w4 i) * Γ.q w1 i + C (w4 Γ.m) * f

/-- `v = Σ_{i<m} c4_i u_i + c4_m f_eval` (`MultiPrepare.vCalc`). -/
noncomputable def v (w1 w4 : ℕ → 𝔽) (x2 x3 : 𝔽) (u : Fin Γ.m → 𝔽) : 𝔽 :=
  ∑ i : Fin Γ.m, w4 i * u i + w4 Γ.m * Γ.fEval w1 x2 x3 u

/-- **The residual** `A = Fin − v − (X − x3)·w`; the guard holds iff `A(τ) = 0`. -/
noncomputable def residual (w1 w4 : ℕ → 𝔽) (x2 x3 : 𝔽) (u : Fin Γ.m → 𝔽) (f w : 𝔽[X]) : 𝔽[X] :=
  Γ.fin w1 w4 f - C (Γ.v w1 w4 x2 x3 u) - (X - C x3) * w

/-! ## The bad sets, each a function of the data fixed before its challenge -/

/-- The defect vector of set `i` at point `z`: `P_{i,j}(z) − y_{i,j,z}`. -/
noncomputable def defect (i : Fin Γ.m) (z : 𝔽) : Fin (Γ.n i) → 𝔽 :=
  fun j => (Γ.poly i j).eval z - Γ.val i j z

/-- **Bad `x1`** (fixed before: the statement `Γ`): for the first (chosen) set and point with a
    false claim, the weights of `x1` cancel its defect vector. -/
def bad1 (F : Features) (fc : FieldConsts 𝔽) : Set 𝔽 :=
  {x1 | ∃ i, ∃ z ∈ Γ.pts i, Γ.defect i z ≠ 0 ∧
      ∑ j : Fin (Γ.n i), weight F fc x1 j * Γ.defect i z j = 0}

/-- **Bad `x2`** (fixed before: `Γ`, `x1`): for a point `z ∈ S_i` with `q_i(z) ≠ r_i(z)`, the
    powers of `x2` cancel `e_k = (q_k − r_k)(z)·Z_{T∖S_k}(z)`. -/
def bad2 (w1 : ℕ → 𝔽) : Set 𝔽 :=
  {x2 | ∃ i, ∃ z ∈ Γ.pts i, (Γ.q w1 i).eval z ≠ (Γ.r w1 i).eval z ∧
      ∑ k : Fin Γ.m, x2 ^ (k : ℕ) * (((Γ.q w1 k - Γ.r w1 k) *
        vanish (Γ.allPts \ Γ.pts k)).eval z) = 0}

/-- **Bad `x3`, on the raw squeezed value** (fixed before: `Γ`, `x1`, `x2`, `f`): `G ≠ 0` and the
    used `x3 = x3Of x3raw` is a root of `G`. -/
def bad3 (F : Features) (fc : FieldConsts 𝔽) (w1 : ℕ → 𝔽) (x2 : 𝔽) (f : 𝔽[X]) : Set 𝔽 :=
  {x3raw | Γ.G w1 x2 f ≠ 0 ∧ (Γ.G w1 x2 f).eval (x3Of F fc x3raw) = 0}

/-- The defect vector at `x3` before `x4`: `δ_i = q_i(x3) − u_i`, `δ_m = f(x3) − f_eval`. -/
noncomputable def defect4 (w1 : ℕ → 𝔽) (x2 x3 : 𝔽) (u : Fin Γ.m → 𝔽) (f : 𝔽[X]) :
    Fin (Γ.m + 1) → 𝔽 :=
  Fin.lastCases (f.eval x3 - Γ.fEval w1 x2 x3 u) (fun i => (Γ.q w1 i).eval x3 - u i)

/-- **Bad `x4`** (fixed before: everything up to the `u_i`): the weights of `x4` cancel the
    non-zero defect vector at `x3`. -/
def bad4 (F : Features) (fc : FieldConsts 𝔽) (w1 : ℕ → 𝔽) (x2 x3 : 𝔽) (u : Fin Γ.m → 𝔽)
    (f : 𝔽[X]) : Set 𝔽 :=
  {x4 | Γ.defect4 w1 x2 x3 u f ≠ 0 ∧
      ∑ i : Fin (Γ.m + 1), weight F fc x4 i * Γ.defect4 w1 x2 x3 u f i = 0}

/-! ## Counts -/

/-- **Count for `x1`**: at most `Σ_i |S_i| · batchErr (n_i)` (union over set and point). Proof:
    `AtMost.biUnion`; each piece by `le_ciSup` on `batchErr` and `batchWeights_getD`. -/
theorem atMost_bad1 (F : Features) (fc : FieldConsts 𝔽) :
    AtMost (Γ.bad1 F fc) (∑ i : Fin Γ.m, (Γ.pts i).card * batchErr F fc (Γ.n i)) := by
  -- Strategy: `bad1 ⊆ ⋃ i, ⋃ z ∈ S_i, {x | Σ_j w_j d_j = 0 ∧ d ≠ 0}`; `AtMost.biUnion` twice.
  sorry

/-- **Count for `x2`**: at most `m − 1`. Proof: `bad2` is in a finite union over the witness only
    through one chosen witness; `atMost_sum_mul_pow` on `e` (non-zero at `i`, since `z ∉ T∖S_i`). -/
theorem atMost_bad2 (w1 : ℕ → 𝔽) : AtMost (Γ.bad2 w1) (Γ.allPts.card * (Γ.m - 1)) := by
  -- Strategy: union over `z ∈ T` (`AtMost.biUnion`), each a root set of `Σ_k x2^k e_k`, `e ≠ 0`.
  sorry

/-- **Count for `x3`**: at most `deg G · fibreMax (x3Of F fc)` raw values. Proof:
    `atMost_roots` and `AtMost.preimage` with the fibre bound `le_ciSup`. -/
theorem atMost_bad3 (F : Features) (fc : FieldConsts 𝔽) (w1 : ℕ → 𝔽) (x2 : 𝔽) (f : 𝔽[X]) :
    AtMost (Γ.bad3 F fc w1 x2 f) ((Γ.G w1 x2 f).natDegree * fibreMax (x3Of F fc)) := by
  -- Strategy: case `G = 0` (empty); else `bad3 ⊆ x3Of ⁻¹' roots`, `AtMost.preimage`.
  sorry

/-- **Degree of `G`**: at most `N − 1 + |T|` when every polynomial has degree `< N`. -/
theorem natDegree_G_le (w1 : ℕ → 𝔽) (x2 : 𝔽) (f : 𝔽[X]) (N : ℕ) (hN : 1 ≤ N)
    (hP : ∀ i j, (Γ.poly i j).natDegree < N) (hf : f.natDegree < N) :
    (Γ.G w1 x2 f).natDegree ≤ N - 1 + Γ.allPts.card := by
  -- Strategy: `natDegree_sub_le`, `natDegree_mul_le`, `natDegree_prod_le`,
  -- `Lagrange.degree_interpolate_lt`, `Finset.card_sdiff`.
  sorry

/-- **Count for `x4`**: at most `batchErr (m + 1)`. Proof: `le_ciSup` at `δ`, `batchWeights_getD`. -/
theorem atMost_bad4 (F : Features) (fc : FieldConsts 𝔽) (w1 : ℕ → 𝔽) (x2 x3 : 𝔽)
    (u : Fin Γ.m → 𝔽) (f : 𝔽[X]) :
    AtMost (Γ.bad4 F fc w1 x2 x3 u f) (batchErr F fc (Γ.m + 1)) := by
  -- Strategy: empty if `δ = 0`; else `bad4 ⊆ {c | Σ_j getD … * δ_j = 0}`, count by `le_ciSup`
  -- (bounded by `Fintype.card 𝔽`), `Set.ncard` to `encard` by finiteness.
  sorry

/-- Untruncated profile: `batchErr F fc n ≤ n − 1` (SPEC §5.3 `batchErr_powers`; Core/Batch). -/
theorem batchErr_le_of_untruncated (F : Features) (fc : FieldConsts 𝔽)
    (h : F.truncatedChallenges = false) (n : ℕ) : batchErr F fc n ≤ n - 1 := by
  -- Strategy: each count is the root set of `Σ_j e_j X^j ≠ 0`: `atMost_sum_mul_pow`.
  sorry

/-! ## The step of each round (read backwards: a good challenge passes the claim down) -/

/-- **Step `x4`**: if `A = 0` and `x4` is not bad, the defects at `x3` vanish: `u_i = q_i(x3)` and
    `f(x3) = f_eval`. Proof: evaluate `A = 0` at `x3`; `Σ_i c4_i δ_i = 0`; definition of `bad4`. -/
theorem step4 (F : Features) (fc : FieldConsts 𝔽) (w1 : ℕ → 𝔽) (x2 x3 x4 : 𝔽)
    (u : Fin Γ.m → 𝔽) (f w : 𝔽[X])
    (hA : Γ.residual w1 (weight F fc x4) x2 x3 u f w = 0)
    (hx4 : x4 ∉ Γ.bad4 F fc w1 x2 x3 u f) : Γ.defect4 w1 x2 x3 u f = 0 := by
  -- Strategy: `congrArg (eval x3) hA`, `eval_finset_sum`, `Fin.sum_univ_castSucc`; by_contra.
  sorry

/-- **Step `x3`**: if the defects at `x3` vanish, `x3 ∉ T` and `x3raw` is not bad, then `G = 0`.
    Proof: `Z_T(x3) = Z_i(x3)·Z_{T∖S_i}(x3)` (`Finset.prod_sdiff`), multiply `f(x3) = f_eval`
    by `Z_T(x3) ≠ 0`; then `G(x3) = 0`; definition of `bad3`. -/
theorem step3 (F : Features) (fc : FieldConsts 𝔽) (w1 : ℕ → 𝔽) (x2 x3raw : 𝔽)
    (u : Fin Γ.m → 𝔽) (f : 𝔽[X]) (hT : x3Of F fc x3raw ∉ Γ.allPts)
    (hδ : Γ.defect4 w1 x2 (x3Of F fc x3raw) u f = 0)
    (hx3 : x3raw ∉ Γ.bad3 F fc w1 x2 f) : Γ.G w1 x2 f = 0 := by
  sorry

/-- **Step `x2`**: if `G = 0` and `x2` is not bad, then `q_i = r_i` on `S_i` for every `i`.
    Proof: evaluate `G = 0` at `z ∈ S_i`: `Z_T(z) = 0`; definition of `bad2`. -/
theorem step2 (w1 : ℕ → 𝔽) (x2 : 𝔽) (f : 𝔽[X]) (hG : Γ.G w1 x2 f = 0)
    (hx2 : x2 ∉ Γ.bad2 w1) : ∀ i, ∀ z ∈ Γ.pts i, (Γ.q w1 i).eval z = (Γ.r w1 i).eval z := by
  sorry

/-- **Step `x1`**: if `q_i = r_i` on `S_i` and `x1` is not bad, every claim is true. Proof:
    `Lagrange.eval_interpolate_at_node` (points of a `Finset` are distinct), so
    `Σ_j c1_j d_{i,j,z} = 0`; definition of `bad1`. -/
theorem step1 (F : Features) (fc : FieldConsts 𝔽) (x1 : 𝔽)
    (hqr : ∀ i, ∀ z ∈ Γ.pts i, (Γ.q (weight F fc x1) i).eval z = (Γ.r (weight F fc x1) i).eval z)
    (hx1 : x1 ∉ Γ.bad1 F fc) : Γ.ClaimsTrue := by
  sorry

end Grouped

/-! ## The deterministic core of the opening -/

open Grouped in
/-- **Opening core (layer E's part of T3).** In words: if the residual of the final equation
    vanishes at `τ` (which is what the pairing check says, `check_iff` + `residual_dichotomy`),
    and `x3` is not an evaluation point (else `fEval` panics), then every claimed evaluation is
    true, or one of `x1 x2 x3raw x4` lies in its bad set, or `τ` is a root of the non-zero
    residual. Hypotheses: `hτ` (from the pairing check), `hT` (from `fEval` not panicking).
    Does not say: that the bad events are rare (the counts above) or that the residual case is
    hard (layer G). Proof: case on `A = 0`; then `step4`, `step3`, `step2`, `step1` in turn. -/
theorem opening_core (Γ : Grouped p) (F : Features) (fc : FieldConsts 𝔽) (τ x1 x2 x3raw x4 : 𝔽)
    (u : Fin Γ.m → 𝔽) (f w : 𝔽[X])
    (hT : x3Of F fc x3raw ∉ Γ.allPts)
    (hτ : (Γ.residual (weight F fc x1) (weight F fc x4) x2 (x3Of F fc x3raw) u f w).eval τ = 0) :
    Γ.ClaimsTrue ∨ x1 ∈ Γ.bad1 F fc ∨ x2 ∈ Γ.bad2 (weight F fc x1) ∨
      x3raw ∈ Γ.bad3 F fc (weight F fc x1) x2 f ∨
      x4 ∈ Γ.bad4 F fc (weight F fc x1) x2 (x3Of F fc x3raw) u f ∨
      Γ.residual (weight F fc x1) (weight F fc x4) x2 (x3Of F fc x3raw) u f w ≠ 0 := by
  -- Strategy: by_cases on each bad set, then chain step4 → step3 → step2 → step1.
  sorry

/-- **Completeness of the opening (verifier side).** If every claim is true, `x3 ∉ T`, `f` is the
    honest quotient `Σ_i x2^i (q_i − r_i)/Z_i`, `u_i = q_i(x3)` and `w = (Fin − v)/(X − x3)`, then
    the residual is the zero polynomial. Hypotheses: `hT` (else `fEval` panics, R/05 §5.8). Proof:
    true claims give `Z_i ∣ q_i − r_i`; `f(x3) = f_eval`; `(X − x3) ∣ Fin − v`. -/
theorem opening_complete (Γ : Grouped p) (w1 w4 : ℕ → 𝔽) (x2 x3 : 𝔽) (hT : x3 ∉ Γ.allPts)
    (hclaims : Γ.ClaimsTrue) :
    let f : 𝔽[X] := ∑ i : Fin Γ.m, C (x2 ^ (i : ℕ)) *
      ((Γ.q w1 i - Γ.r w1 i) /ₘ Grouped.vanish (Γ.pts i))
    let u : Fin Γ.m → 𝔽 := fun i => (Γ.q w1 i).eval x3
    let w : 𝔽[X] := (Γ.fin w1 w4 f - C (Γ.v w1 w4 x2 x3 u)) /ₘ (X - C x3)
    Γ.residual w1 w4 x2 x3 u f w = 0 := by
  -- Strategy: `Lagrange` uniqueness gives `Z_i ∣ q_i − r_i` (`dvd_iff_isRoot` on each node);
  -- `modByMonic_add_div`, `mul_divByMonic_eq_iff_isRoot` for the last division.
  sorry

end Midfall.Security.Opening
