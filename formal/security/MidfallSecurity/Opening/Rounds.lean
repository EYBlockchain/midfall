import MidfallSecurity.Opening.Pairing
import MidfallSecurity.Core.Count

/-!
# Opening.Rounds: the four challenges of the multi-point opening as counts, and the core theorem

* What this file is: the multi-open of `multiPrepare` (`Reference/Exec/Kzg/MultiOpen.lean`)
  written on polynomials (`Grouped`, R/05 §1.6, §7.2), the bad set of each of `x1 x2 x3 x4` as a
  function of what is fixed before it, its count (`AtMost`), the step lemma of each round, and the
  deterministic core `opening_core`: true claims, or a bad challenge, or `τ` a root.
* Where it sits: imports `Opening/Pairing`, `Core/Count`; consumed by layer F (assembly) and G.
* Status (2026-12-27, wave 1b): every theorem of this file is proved; `bad2` is on one chosen
  witness (`witness2`, proposal C1), so `atMost_bad2` counts `m − 1`. Helpers: `pts_subset`,
  `witness2_spec`, `witness2_isSome`,
  `eval_vanish*`, `vanish_monic`, `natDegree_vanish`, `atMost_sum_mul_pow_pred`,
  `atMost_fibreMax`, `atMost_weight_cancel`, `eval_q`, `eval_r_of_mem`, `eval_G_eq_zero`.
* What it does not do: the link from the executable `buildQ`/`fEval`/`finalCom`/`vCalc` to these
  formulas (`Opening/Guard.lean`, R/05 §3.5 code lemmas 1-5); probability; a bound on
  `fibreMax (x3Of F fc)` (it is `1` untruncated and at most Core's `truncMult` truncated).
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

/-- **Bad `x1`** (fixed before: the statement `Γ`): for **some** set `i` and point `z ∈ S_i` whose
    defect vector `d = (P_{i,j}(z) − y_{i,j,z})_j` is non-zero, the weights of `x1` cancel it
    (`Σ_j weight x1 j · d_j = 0`). A union over all such `(i, z)`, not one chosen pair; hence the
    count `Σ_i |S_i| · batchErr (n_i)` of `atMost_bad1`. -/
def bad1 (F : Features) (fc : FieldConsts 𝔽) : Set 𝔽 :=
  {x1 | ∃ i, ∃ z ∈ Γ.pts i, Γ.defect i z ≠ 0 ∧
      ∑ j : Fin (Γ.n i), weight F fc x1 j * Γ.defect i z j = 0}

/-- **The chosen witness for `x2`** (a function of `Γ` and the `x1` weights only, so fixed before
    `x2`): a point `z ∈ T` at which some set `i` with `z ∈ S_i` has `q_i(z) ≠ r_i(z)`, chosen once
    and for all by `Classical.choose`; `none` when there is no such point (proposal C1). -/
noncomputable def witness2 (w1 : ℕ → 𝔽) : Option 𝔽 :=
  open Classical in
  if h : ∃ z ∈ Γ.allPts, ∃ i, z ∈ Γ.pts i ∧ (Γ.q w1 i).eval z ≠ (Γ.r w1 i).eval z then
    some (Classical.choose h)
  else none

/-- **Bad `x2`** (fixed before: `Γ`, `x1`): at the chosen witness `z` (`witness2`), the powers of
    `x2` cancel `e_k = ((q_k − r_k)·Z_{T∖S_k})(z)`. One root set, not a union over points; hence
    the count `m − 1` of `atMost_bad2` (BDFG20 Claim 3.2; proposal C1). Empty when there is no
    witness. -/
def bad2 (w1 : ℕ → 𝔽) : Set 𝔽 :=
  {x2 | ∃ z, Γ.witness2 w1 = some z ∧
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

/-! ## Facts on the vanishing polynomial and on the counts, used below -/

/-- Every set of the grouping is inside the set of all points. -/
theorem pts_subset (i : Fin Γ.m) : Γ.pts i ⊆ Γ.allPts :=
  -- `allPts` is the union of the `pts i`.
  Finset.subset_biUnion_of_mem Γ.pts (Finset.mem_univ i)

/-- The value of the vanishing polynomial: `Z_s(z) = ∏_{z' ∈ s} (z − z')`. -/
theorem eval_vanish (s : Finset 𝔽) (z : 𝔽) : (vanish s).eval z = ∏ z' ∈ s, (z - z') := by
  -- `eval` of a product is the product of the `eval`s.
  unfold vanish
  rw [eval_prod]
  simp

/-- The vanishing polynomial of `s` is not zero outside `s`. -/
theorem eval_vanish_ne_zero {s : Finset 𝔽} {z : 𝔽} (hz : z ∉ s) : (vanish s).eval z ≠ 0 := by
  -- No factor `z − z'` is zero.
  rw [eval_vanish, Finset.prod_ne_zero_iff]
  intro z' hz'
  exact sub_ne_zero.2 fun h => hz (by rwa [h])

/-- The vanishing polynomial of `s` is zero on `s`. -/
theorem eval_vanish_eq_zero {s : Finset 𝔽} {z : 𝔽} (hz : z ∈ s) : (vanish s).eval z = 0 := by
  -- The factor `z − z` is zero.
  rw [eval_vanish]
  exact Finset.prod_eq_zero hz (sub_self z)

/-- The vanishing polynomial is monic. -/
theorem vanish_monic (s : Finset 𝔽) : (vanish s).Monic :=
  -- A product of monic factors `X − z`.
  monic_prod_of_monic _ _ fun z _ => monic_X_sub_C z

/-- The vanishing polynomial of `s` has degree `|s|`. -/
theorem natDegree_vanish (s : Finset 𝔽) : (vanish s).natDegree = s.card := by
  -- The degree of a product of monic polynomials is the sum of the degrees, here `1` each.
  unfold vanish
  rw [natDegree_prod_of_monic _ _ fun z _ => monic_X_sub_C z]
  simp

/-- **Split of `Z_T` at a set of the grouping**: `Z_T(z) = Z_{S_i}(z) · Z_{T∖S_i}(z)`. -/
theorem eval_vanish_split (i : Fin Γ.m) (z : 𝔽) :
    (vanish Γ.allPts).eval z =
      (vanish (Γ.pts i)).eval z * (vanish (Γ.allPts \ Γ.pts i)).eval z := by
  -- `Finset.prod_sdiff` with `S_i ⊆ T`.
  rw [eval_vanish, eval_vanish, eval_vanish]
  exact (Finset.prod_sdiff (Γ.pts_subset i)).symm.trans (mul_comm _ _)

/-- **What the witness of `x2` is**: a point of some `S_i` where `q_i ≠ r_i`. -/
theorem witness2_spec {w1 : ℕ → 𝔽} {z : 𝔽} (h : Γ.witness2 w1 = some z) :
    ∃ i, z ∈ Γ.pts i ∧ (Γ.q w1 i).eval z ≠ (Γ.r w1 i).eval z := by
  -- Unfold the choice; the `none` branch contradicts `h`.
  by_cases hex : ∃ z ∈ Γ.allPts, ∃ i, z ∈ Γ.pts i ∧ (Γ.q w1 i).eval z ≠ (Γ.r w1 i).eval z
  · rw [witness2, dite_eq_left hex] at h
    obtain rfl := Option.some.inj h
    exact (Classical.choose_spec hex).2
  · rw [witness2, dite_eq_right hex] at h
    cases h

/-- **The witness of `x2` exists** as soon as some `q_i ≠ r_i` at a point of `S_i`. -/
theorem witness2_isSome {w1 : ℕ → 𝔽} {i : Fin Γ.m} {z : 𝔽} (hz : z ∈ Γ.pts i)
    (hne : (Γ.q w1 i).eval z ≠ (Γ.r w1 i).eval z) : ∃ z', Γ.witness2 w1 = some z' := by
  -- The condition of the choice holds at `z`.
  have hex : ∃ z ∈ Γ.allPts, ∃ i, z ∈ Γ.pts i ∧ (Γ.q w1 i).eval z ≠ (Γ.r w1 i).eval z :=
    ⟨z, Γ.pts_subset i hz, i, hz, hne⟩
  exact ⟨_, by rw [witness2, dite_eq_left hex]⟩

omit [Fact (Nat.Prime p)] in
/-- **`atMost_sum_mul_pow` for a vector of any length `m`**: a non-zero vector of `m` entries
    combined by the powers `y ^ i` vanishes for at most `m − 1` values of `y`. -/
theorem atMost_sum_mul_pow_pred {K : Type} [CommRing K] [IsDomain K] {m : ℕ} {a : Fin m → K}
    (ha : a ≠ 0) : AtMost {y : K | ∑ i : Fin m, a i * y ^ (i : ℕ) = 0} (m - 1) := by
  -- `m = 0` is impossible (the only vector is zero); otherwise Core's lemma.
  cases m with
  | zero => exact absurd (_root_.funext fun i => Fin.elim0 i) ha
  | succ m => simpa using atMost_sum_mul_pow ha

omit [Fact (Nat.Prime p)] in
/-- **A fibre has at most `fibreMax` elements** (on a finite type). -/
theorem atMost_fibreMax {α β : Type} [Finite α] (f : α → β) (b : β) :
    AtMost (f ⁻¹' {b}) (fibreMax f) := by
  -- `le_ciSup`, the family being bounded by `Nat.card α`.
  rw [atMost_iff_ncard (Set.toFinite _)]
  exact le_ciSup (f := fun b => Set.ncard (f ⁻¹' {b}))
    ⟨Nat.card α, by rintro _ ⟨b', rfl⟩; exact Set.ncard_le_card _⟩ b

/-- **The weights cancel a fixed non-zero vector for at most `batchErr` challenges.**

    * In words: for a vector `e` of `n` errors, at most `batchErr F fc n` challenges `c` give
      `e ≠ 0` and `Σ_j weight c j · e_j = 0`.
    * Hypotheses: none (the set is empty when `e = 0`).
    * Does not say: how large `batchErr` is (`batchErr_le_of_untruncated`, Core's `batchErr_two`).
    * Proof: `batchWeights_getD` turns the set into the one `batchErr` takes the supremum of;
      `le_ciSup`, the family being bounded by the size of the field. -/
theorem atMost_weight_cancel (F : Features) (fc : FieldConsts 𝔽) {n : ℕ} (e : Fin n → 𝔽) :
    AtMost {c : 𝔽 | e ≠ 0 ∧ ∑ j : Fin n, weight F fc c j * e j = 0} (batchErr F fc n) := by
  -- Empty for `e = 0`; otherwise inside the set of index `⟨e, he⟩` of the supremum.
  by_cases he : e = 0
  · exact (atMost_empty _).mono (fun c hc => absurd he hc.1) le_rfl
  · have hsub : {c : 𝔽 | e ≠ 0 ∧ ∑ j : Fin n, weight F fc c j * e j = 0} ⊆
        {c : 𝔽 | ∑ j : Fin n, (batchWeights F fc c n).getD j 0 * e j = 0} := by
      intro c hc
      exact (Finset.sum_congr rfl fun j _ => by rw [batchWeights_getD F fc c j.2]).trans hc.2
    have hbdd : BddAbove (Set.range fun e' : {e : Fin n → 𝔽 // e ≠ 0} =>
        Set.ncard {c : 𝔽 | ∑ j : Fin n, (batchWeights F fc c n).getD j 0 * e'.1 j = 0}) :=
      ⟨Nat.card 𝔽, by rintro _ ⟨e', rfl⟩; exact Set.ncard_le_card _⟩
    have hle := le_ciSup hbdd ⟨e, he⟩
    rw [atMost_iff_ncard (Set.toFinite _)]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hle

/-! ## Counts -/

/-- **Count for `x1`**: at most `Σ_i |S_i| · batchErr (n_i)` (union over set and point). Proof:
    `AtMost.biUnion`; each piece by `le_ciSup` on `batchErr` and `batchWeights_getD`. -/
theorem atMost_bad1 (F : Features) (fc : FieldConsts 𝔽) :
    AtMost (Γ.bad1 F fc) (∑ i : Fin Γ.m, (Γ.pts i).card * batchErr F fc (Γ.n i)) := by
  -- Strategy: `bad1 ⊆ ⋃ i, ⋃ z ∈ S_i, {x | d ≠ 0 ∧ Σ_j w_j d_j = 0}`; each piece by
  -- `atMost_weight_cancel`; `AtMost.biUnion` inside `AtMost.iUnion`.
  have hsub : Γ.bad1 F fc ⊆ ⋃ i, ⋃ z ∈ Γ.pts i,
      {c : 𝔽 | Γ.defect i z ≠ 0 ∧ ∑ j : Fin (Γ.n i), weight F fc c j * Γ.defect i z j = 0} := by
    rintro x ⟨i, z, hz, hne, hsum⟩
    simp only [Set.mem_iUnion]
    exact ⟨i, z, hz, hne, hsum⟩
  refine (AtMost.iUnion fun i => AtMost.biUnion (Γ.pts i) fun z _ =>
    atMost_weight_cancel F fc (Γ.defect i z)).mono hsub (le_of_eq ?_)
  simp [Finset.sum_const]

/-- **Count for `x2`**: at most `m − 1` (proposal C1). Proof: without a witness `bad2` is empty;
    with the witness `z` (`witness2`), `bad2` is inside the root set of `Σ_k e_k x2^k`,
    `e_k = ((q_k − r_k)·Z_{T∖S_k})(z)`, and `e` is non-zero at the `i` with `z ∈ S_i` and
    `q_i(z) ≠ r_i(z)` (`Z_{T∖S_i}(z) ≠ 0`); `atMost_sum_mul_pow_pred`. -/
theorem atMost_bad2 (w1 : ℕ → 𝔽) : AtMost (Γ.bad2 w1) (Γ.m - 1) := by
  -- Strategy: case on the witness; then one root set of a non-zero vector combined by powers.
  rcases hw : Γ.witness2 w1 with _ | z
  · refine (atMost_empty _).mono ?_ le_rfl
    rintro x2 ⟨z, hz, _⟩
    rw [hw] at hz
    cases hz
  · obtain ⟨i, hzi, hne⟩ := Γ.witness2_spec hw
    let e : Fin Γ.m → 𝔽 := fun k =>
      ((Γ.q w1 k - Γ.r w1 k) * vanish (Γ.allPts \ Γ.pts k)).eval z
    have he : e ≠ 0 := by
      intro h0
      have hi := congrFun h0 i
      simp only [e, eval_mul, eval_sub, Pi.zero_apply] at hi
      exact mul_ne_zero (sub_ne_zero.2 hne)
        (eval_vanish_ne_zero fun h => (Finset.mem_sdiff.1 h).2 hzi) hi
    refine (atMost_sum_mul_pow_pred he).mono ?_ le_rfl
    rintro x2 ⟨z', hz', hsum⟩
    rw [hw] at hz'
    obtain rfl := Option.some.inj hz'
    exact (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans hsum

/-- **Count for `x3`**: at most `deg G · fibreMax (x3Of F fc)` raw values. Proof:
    `atMost_roots` and `AtMost.preimage` with the fibre bound `le_ciSup`. -/
theorem atMost_bad3 (F : Features) (fc : FieldConsts 𝔽) (w1 : ℕ → 𝔽) (x2 : 𝔽) (f : 𝔽[X]) :
    AtMost (Γ.bad3 F fc w1 x2 f) ((Γ.G w1 x2 f).natDegree * fibreMax (x3Of F fc)) := by
  -- Strategy: case `G = 0` (empty); else `bad3 ⊆ x3Of ⁻¹' roots`, `AtMost.preimage` with the
  -- fibres bounded by `atMost_fibreMax`.
  by_cases hG : Γ.G w1 x2 f = 0
  · exact (atMost_empty _).mono (fun c hc => absurd hG hc.1) (Nat.zero_le _)
  · refine ((atMost_roots hG).preimage (x3Of F fc) fun c _ => atMost_fibreMax _ c).mono ?_ le_rfl
    intro x hx
    exact hx.2

/-- **Degree of `G`**: at most `N − 1 + |T|` when every polynomial has degree `< N`. -/
theorem natDegree_G_le (w1 : ℕ → 𝔽) (x2 : 𝔽) (f : 𝔽[X]) (N : ℕ) (hN : 1 ≤ N)
    (hP : ∀ i j, (Γ.poly i j).natDegree < N) (hf : f.natDegree < N) :
    (Γ.G w1 x2 f).natDegree ≤ N - 1 + Γ.allPts.card := by
  -- Strategy: `natDegree_sub_le`, `natDegree_mul_le`, `natDegree_vanish`,
  -- `Lagrange.degree_interpolate_lt`, `Finset.card_sdiff_add_card_eq_card`. The `f`-term has degree
  -- `≤ (N − 1) + |T|`; in the term `i`, `q_i` has degree `≤ N − 1` and `r_i` degree `< |S_i|`,
  -- times `Z_{T∖S_i}` of degree `|T| − |S_i|`.
  have hq : ∀ i, (Γ.q w1 i).natDegree ≤ N - 1 := fun i => by
    unfold q
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans ?_
    have := hP i j
    omega
  have hcard : ∀ i, (Γ.allPts \ Γ.pts i).card + (Γ.pts i).card = Γ.allPts.card := fun i =>
    Finset.card_sdiff_add_card_eq_card (Γ.pts_subset i)
  have hr : ∀ i, (Γ.r w1 i).natDegree + (Γ.allPts \ Γ.pts i).card ≤ Γ.allPts.card := fun i => by
    have hc := hcard i
    by_cases h0 : Γ.r w1 i = 0
    · rw [h0, natDegree_zero]
      omega
    · have hlt : (Γ.r w1 i).degree < (Γ.pts i).card :=
        Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
      have hnat : (Γ.r w1 i).natDegree < (Γ.pts i).card := by
        rwa [degree_eq_natDegree h0, Nat.cast_lt] at hlt
      omega
  unfold G
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_vanish]
    omega
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine natDegree_mul_le.trans ?_
    rw [natDegree_vanish]
    have h1 := (natDegree_C_mul_le (x2 ^ (i : ℕ)) (Γ.q w1 i - Γ.r w1 i)).trans
      (natDegree_sub_le (Γ.q w1 i) (Γ.r w1 i))
    have h2 := hq i
    have h3 := hr i
    have h4 := hcard i
    rcases max_cases (Γ.q w1 i).natDegree (Γ.r w1 i).natDegree with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
      rw [hm] at h1 <;> omega

/-- **Count for `x4`**: at most `batchErr (m + 1)`. Proof: `le_ciSup` at `δ`, `batchWeights_getD`. -/
theorem atMost_bad4 (F : Features) (fc : FieldConsts 𝔽) (w1 : ℕ → 𝔽) (x2 x3 : 𝔽)
    (u : Fin Γ.m → 𝔽) (f : 𝔽[X]) :
    AtMost (Γ.bad4 F fc w1 x2 x3 u f) (batchErr F fc (Γ.m + 1)) := by
  -- Strategy: empty if `δ = 0`; else `bad4 ⊆ {c | Σ_j getD … * δ_j = 0}`, count by `le_ciSup`
  -- (bounded by the size of `𝔽`): this is `atMost_weight_cancel` at `δ`.
  exact atMost_weight_cancel F fc (Γ.defect4 w1 x2 x3 u f)

/-- Untruncated profile: `batchErr F fc n ≤ n − 1` (SPEC §5.3 `batchErr_powers`; Core/Batch). -/
theorem batchErr_le_of_untruncated (F : Features) (fc : FieldConsts 𝔽)
    (h : F.truncatedChallenges = false) (n : ℕ) : batchErr F fc n ≤ n - 1 := by
  -- Strategy: each count is the root set of `Σ_j e_j X^j ≠ 0`: `atMost_sum_mul_pow_pred`; then
  -- `ciSup_le'` (the supremum over an empty family is `0` in `ℕ`).
  unfold batchErr
  refine ciSup_le' fun ⟨e, he⟩ => ?_
  have hset : {c : 𝔽 | ∑ j : Fin n, (batchWeights F fc c n).getD j 0 * e j = 0} =
      {y : 𝔽 | ∑ j : Fin n, e j * y ^ (j : ℕ) = 0} := by
    ext c
    simp only [Set.mem_ofPred_eq]
    refine Eq.congr_left (Finset.sum_congr rfl fun j _ => ?_)
    rw [batchWeights_getD F fc c j.2, mul_comm]
    simp [weight, h]
  rw [hset]
  exact (atMost_iff_ncard (Set.toFinite _)).1 (atMost_sum_mul_pow_pred he)

/-- The value of `q_i` at a point: `q_i(z) = Σ_j c1_j · P_{i,j}(z)`. -/
theorem eval_q (w1 : ℕ → 𝔽) (i : Fin Γ.m) (z : 𝔽) :
    (Γ.q w1 i).eval z = ∑ j : Fin (Γ.n i), w1 j * (Γ.poly i j).eval z := by
  -- `eval` of a sum of scalar multiples.
  simp [q, eval_finsetSum]

/-- The value of `r_i` at a point of `S_i`: the batched claimed value
    `r_i(z) = Σ_j c1_j · y_{i,j,z}` (the interpolant takes its values at its nodes). -/
theorem eval_r_of_mem (w1 : ℕ → 𝔽) (i : Fin Γ.m) {z : 𝔽} (hz : z ∈ Γ.pts i) :
    (Γ.r w1 i).eval z = ∑ j : Fin (Γ.n i), w1 j * Γ.val i j z :=
  -- `Lagrange.eval_interpolate_at_node`, the nodes `id` being distinct.
  Lagrange.eval_interpolate_at_node (v := id)
    (fun z => ∑ j : Fin (Γ.n i), w1 j * Γ.val i j z) (Set.injOn_id _) hz

/-- **The value of `G` at a good `x3`.** In words: if the defects at `x3` vanish
    (`u_i = q_i(x3)`, `f(x3) = f_eval`) and `x3` is not an evaluation point, then `G(x3) = 0`.
    Proof: `f(x3)·Z_T(x3) = Σ_i x2^i (u_i − r_i(x3)) Z_T(x3) / Z_i(x3)` and
    `Z_T(x3) = Z_i(x3)·Z_{T∖S_i}(x3)` with `Z_i(x3) ≠ 0`; term by term. -/
theorem eval_G_eq_zero (w1 : ℕ → 𝔽) (x2 x3 : 𝔽) (u : Fin Γ.m → 𝔽) (f : 𝔽[X])
    (hT : x3 ∉ Γ.allPts) (hδ : Γ.defect4 w1 x2 x3 u f = 0) : (Γ.G w1 x2 f).eval x3 = 0 := by
  -- Read `δ = 0` entry by entry, then compare the two sums of `G(x3)` term by term.
  have hu : ∀ i, (Γ.q w1 i).eval x3 = u i := fun i => by
    have := congrFun hδ (Fin.castSucc i)
    simpa [defect4, sub_eq_zero] using this
  have hfe : f.eval x3 = Γ.fEval w1 x2 x3 u := by
    have := congrFun hδ (Fin.last Γ.m)
    simpa [defect4, sub_eq_zero] using this
  have hZi : ∀ i, (vanish (Γ.pts i)).eval x3 ≠ 0 := fun i =>
    eval_vanish_ne_zero fun h => hT (Γ.pts_subset i h)
  unfold G
  rw [eval_sub, eval_mul, hfe, eval_finsetSum, sub_eq_zero]
  unfold fEval
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Γ.eval_vanish_split i, eval_mul, eval_mul, eval_C, eval_sub, hu i]
  field_simp [hZi i]

/-! ## The step of each round (read backwards: a good challenge passes the claim down) -/

/-- **Step `x4`**: if `A = 0` and `x4` is not bad, the defects at `x3` vanish: `u_i = q_i(x3)` and
    `f(x3) = f_eval`. Proof: evaluate `A = 0` at `x3`; `Σ_i c4_i δ_i = 0`; definition of `bad4`. -/
theorem step4 (F : Features) (fc : FieldConsts 𝔽) (w1 : ℕ → 𝔽) (x2 x3 x4 : 𝔽)
    (u : Fin Γ.m → 𝔽) (f w : 𝔽[X])
    (hA : Γ.residual w1 (weight F fc x4) x2 x3 u f w = 0)
    (hx4 : x4 ∉ Γ.bad4 F fc w1 x2 x3 u f) : Γ.defect4 w1 x2 x3 u f = 0 := by
  -- Strategy: `congrArg (eval x3) hA`, `eval_finsetSum`, `Fin.sum_univ_castSucc`; by_contra.
  -- At `x3` the term `(X − x3)·w` vanishes and `A(x3) = Σ_{i ≤ m} c4_i δ_i`.
  have hsum : ∑ i : Fin (Γ.m + 1), weight F fc x4 i * Γ.defect4 w1 x2 x3 u f i = 0 := by
    have h := congrArg (eval x3) hA
    simp only [residual, fin, v, eval_sub, eval_add, eval_mul, eval_C, eval_X, sub_self,
      zero_mul, sub_zero, eval_finsetSum, eval_zero] at h
    rw [Fin.sum_univ_castSucc]
    simp only [defect4, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc,
      Fin.val_last, mul_sub, Finset.sum_sub_distrib]
    linear_combination h
  by_contra hne
  exact hx4 ⟨hne, hsum⟩

/-- **Step `x3`**: if the defects at `x3` vanish, `x3 ∉ T` and `x3raw` is not bad, then `G = 0`.
    Proof: `Z_T(x3) = Z_i(x3)·Z_{T∖S_i}(x3)` (`Finset.prod_sdiff`), multiply `f(x3) = f_eval`
    by `Z_T(x3) ≠ 0`; then `G(x3) = 0`; definition of `bad3`. -/
theorem step3 (F : Features) (fc : FieldConsts 𝔽) (w1 : ℕ → 𝔽) (x2 x3raw : 𝔽)
    (u : Fin Γ.m → 𝔽) (f : 𝔽[X]) (hT : x3Of F fc x3raw ∉ Γ.allPts)
    (hδ : Γ.defect4 w1 x2 (x3Of F fc x3raw) u f = 0)
    (hx3 : x3raw ∉ Γ.bad3 F fc w1 x2 f) : Γ.G w1 x2 f = 0 := by
  -- If `G ≠ 0`, `eval_G_eq_zero` puts `x3raw` in `bad3`.
  by_contra hG
  exact hx3 ⟨hG, Γ.eval_G_eq_zero w1 x2 _ u f hT hδ⟩

/-- **Step `x2`**: if `G = 0` and `x2` is not bad, then `q_i = r_i` on `S_i` for every `i`.
    Proof: otherwise the witness `z'` of `x2` exists (`witness2_isSome`); evaluate `G = 0` at
    `z' ∈ T`: `Z_T(z') = 0`; definition of `bad2`. -/
theorem step2 (w1 : ℕ → 𝔽) (x2 : 𝔽) (f : 𝔽[X]) (hG : Γ.G w1 x2 f = 0)
    (hx2 : x2 ∉ Γ.bad2 w1) : ∀ i, ∀ z ∈ Γ.pts i, (Γ.q w1 i).eval z = (Γ.r w1 i).eval z := by
  -- A point `z ∈ S_i` with `q_i(z) ≠ r_i(z)` makes the witness `z'` of `x2` exist; there
  -- `G(z') = 0` and `Z_T(z') = 0` leave `Σ_k x2^k ((q_k − r_k) Z_{T∖S_k})(z') = 0`: `x2 ∈ bad2`.
  intro i z hz
  by_contra hne
  apply hx2
  obtain ⟨z', hw⟩ := Γ.witness2_isSome hz hne
  obtain ⟨i', hzi', _⟩ := Γ.witness2_spec hw
  refine ⟨z', hw, ?_⟩
  have h := congrArg (eval z') hG
  unfold G at h
  rw [eval_zero, eval_sub, eval_mul, eval_vanish_eq_zero (Γ.pts_subset i' hzi'), mul_zero,
    zero_sub, neg_eq_zero, eval_finsetSum] at h
  refine (Finset.sum_congr rfl fun k _ => ?_).trans h
  simp only [eval_mul, eval_C, mul_assoc]

/-- **Step `x1`**: if `q_i = r_i` on `S_i` and `x1` is not bad, every claim is true. Proof:
    `Lagrange.eval_interpolate_at_node` (points of a `Finset` are distinct), so
    `Σ_j c1_j d_{i,j,z} = 0`; definition of `bad1`. -/
theorem step1 (F : Features) (fc : FieldConsts 𝔽) (x1 : 𝔽)
    (hqr : ∀ i, ∀ z ∈ Γ.pts i, (Γ.q (weight F fc x1) i).eval z = (Γ.r (weight F fc x1) i).eval z)
    (hx1 : x1 ∉ Γ.bad1 F fc) : Γ.ClaimsTrue := by
  -- A false claim at `(i, j, z)` gives a non-zero defect vector `d` with `Σ_j c1_j d_j =
  -- q_i(z) − r_i(z) = 0`, i.e. `x1 ∈ bad1`.
  intro i j z hz
  by_contra hne
  apply hx1
  refine ⟨i, z, hz, fun h0 => hne ?_, ?_⟩
  · have := congrFun h0 j
    simpa [defect, sub_eq_zero] using this
  · have h := hqr i z hz
    rw [eval_q, eval_r_of_mem _ _ _ hz] at h
    simp only [defect, mul_sub, Finset.sum_sub_distrib, h, sub_self]

end Grouped

/-! ## The deterministic core of the opening -/

open Grouped in
/-- **Opening core (layer E's part of T3).** In words: if the residual of the final equation
    vanishes at `τ` (which is what the pairing check says, `check_iff` + `residual_dichotomy`),
    and `x3` is not an evaluation point (else `fEval` panics), then every claimed evaluation is
    true, or one of `x1 x2 x3raw x4` lies in its bad set, or `τ` is a root of the non-zero
    residual. Hypotheses: `hτ` (from the pairing check), `hT` (from `fEval` not panicking).
    Does not say: that the bad events are rare (the counts above) or that the residual case is
    hard (layer G). Proof: case on `A = 0`; then `step4`, `step3`, `step2`, `step1` in turn.
    Note: the proof does not use `hτ`; the last disjunct `A ≠ 0` would be the root event of
    layer G only together with `hτ` (`A(τ) = 0`), which the statement does not repeat. -/
theorem opening_core (Γ : Grouped p) (F : Features) (fc : FieldConsts 𝔽) (τ x1 x2 x3raw x4 : 𝔽)
    (u : Fin Γ.m → 𝔽) (f w : 𝔽[X])
    (hT : x3Of F fc x3raw ∉ Γ.allPts)
    (hτ : (Γ.residual (weight F fc x1) (weight F fc x4) x2 (x3Of F fc x3raw) u f w).eval τ = 0) :
    Γ.ClaimsTrue ∨ x1 ∈ Γ.bad1 F fc ∨ x2 ∈ Γ.bad2 (weight F fc x1) ∨
      x3raw ∈ Γ.bad3 F fc (weight F fc x1) x2 f ∨
      x4 ∈ Γ.bad4 F fc (weight F fc x1) x2 (x3Of F fc x3raw) u f ∨
      Γ.residual (weight F fc x1) (weight F fc x4) x2 (x3Of F fc x3raw) u f w ≠ 0 := by
  -- Strategy: by_cases on each bad set, then chain step4 → step3 → step2 → step1.
  by_cases hA : Γ.residual (weight F fc x1) (weight F fc x4) x2 (x3Of F fc x3raw) u f w = 0
  · by_cases h4 : x4 ∈ Γ.bad4 F fc (weight F fc x1) x2 (x3Of F fc x3raw) u f
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    have hδ := Γ.step4 F fc _ x2 _ x4 u f w hA h4
    by_cases h3 : x3raw ∈ Γ.bad3 F fc (weight F fc x1) x2 f
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    have hG := Γ.step3 F fc _ x2 x3raw u f hT hδ h3
    by_cases h2 : x2 ∈ Γ.bad2 (weight F fc x1)
    · exact Or.inr (Or.inr (Or.inl h2))
    have hqr := Γ.step2 _ x2 f hG h2
    by_cases h1 : x1 ∈ Γ.bad1 F fc
    · exact Or.inr (Or.inl h1)
    exact Or.inl (Γ.step1 F fc x1 hqr h1)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hA))))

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
  -- In detail: (1) each `X − z`, `z ∈ S_i`, divides `q_i − r_i` (true claims), and these factors
  -- are pairwise coprime, so `Z_i ∣ q_i − r_i`; (2) so `((q_i − r_i) /ₘ Z_i)(x3)` is
  -- `(q_i(x3) − r_i(x3)) / Z_i(x3)` and `f(x3) = f_eval`; (3) so `(Fin − v)(x3) = 0`, and the
  -- remainder of `Fin − v` by `X − x3`, which is the residual, is `C 0 = 0`.
  intro f u w
  have hdvd : ∀ i, Grouped.vanish (Γ.pts i) ∣ Γ.q w1 i - Γ.r w1 i := fun i => by
    unfold Grouped.vanish
    refine Finset.prod_dvd_of_coprime ?_ fun z hz => ?_
    · exact (Polynomial.pairwise_coprime_X_sub_C (s := id) Function.injective_id).set_pairwise _
    · rw [dvd_iff_isRoot, IsRoot, eval_sub, sub_eq_zero, Γ.eval_q, Γ.eval_r_of_mem _ _ hz]
      exact Finset.sum_congr rfl fun j _ => by rw [hclaims i j z hz]
  have hdiv : ∀ i, ((Γ.q w1 i - Γ.r w1 i) /ₘ Grouped.vanish (Γ.pts i)).eval x3 =
      ((Γ.q w1 i).eval x3 - (Γ.r w1 i).eval x3) / (Grouped.vanish (Γ.pts i)).eval x3 :=
        fun i => by
    have hZ : (Grouped.vanish (Γ.pts i)).eval x3 ≠ 0 :=
      Grouped.eval_vanish_ne_zero fun h => hT (Γ.pts_subset i h)
    have hmul := modByMonic_add_div (Γ.q w1 i - Γ.r w1 i) (Grouped.vanish (Γ.pts i))
    rw [(modByMonic_eq_zero_iff_dvd (Grouped.vanish_monic _)).2 (hdvd i), zero_add] at hmul
    have hev := congrArg (eval x3) hmul
    rw [eval_mul, eval_sub] at hev
    rw [eq_div_iff hZ, mul_comm, hev]
  have hf : f.eval x3 = Γ.fEval w1 x2 x3 u := by
    simp only [f, u, Grouped.fEval, eval_finsetSum, eval_mul, eval_C, hdiv, mul_div_assoc]
  have hA : (Γ.fin w1 w4 f - C (Γ.v w1 w4 x2 x3 u)).eval x3 = 0 := by
    simp only [Grouped.fin, Grouped.v, eval_sub, eval_add, eval_finsetSum, eval_mul, eval_C, hf, u, sub_self]
  have hmod := modByMonic_add_div (Γ.fin w1 w4 f - C (Γ.v w1 w4 x2 x3 u)) (X - C x3)
  rw [modByMonic_X_sub_C_eq_C_eval, hA, C_0, zero_add] at hmod
  show Γ.fin w1 w4 f - C (Γ.v w1 w4 x2 x3 u) - (X - C x3) * w = 0
  rw [sub_eq_zero]
  exact hmod.symm

end Midfall.Security.Opening
