import MidfallSecurity.Opening.Code.Interp

/-!
# Opening.Code.FEval: code lemma 4, what `fEval` returns

* What this file is: chapter E §5, code lemma 4. When `MultiPrepare.fEval`
  (`Reference/Exec/Kzg/MultiOpen.lean:205`) succeeds: `x3` is no point of any set, each set's
  points are distinct with one evaluation per point, and the result is
  `Σ_i x2^i (u_i − r_i(x3)) / Π_{z ∈ S_i} (x3 − z)` (Horner over the reversed list).
* Where it sits: imports `Opening/Code/Interp` (code lemma 3); used by `Opening/Guard`.
* Main declarations: `fEval_sound`; the helpers `fEval_foldl_den` (the denominator as a product)
  and `fEval_horner` (Horner's rule for a fold that may fail).
* Status (2026-12-27, wave 2): proved (no `sorry`).
* What it does not do: relate `r_i` to the `Grouped` interpolant (`Opening/Guard`).
-/

set_option autoImplicit false

namespace Midfall.Security.Opening

open Polynomial Midfall Midfall.Halo2 Midfall.Reference

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The denominator of `fEval` as a product.** The running product `c · Π (x3 − q)` over a
    list, as `fEval` computes it with `Array.foldl` (`MultiOpen.lean:213`). -/
theorem fEval_foldl_den (x3 : Fr p) : ∀ (l : List (Fr p)) (c : Fr p),
    l.foldl (fun a q => a * (x3 - q)) c = c * (l.map (x3 - ·)).prod
  | [], c => by simp
  | q :: l, c => by
      rw [List.foldl_cons, fEval_foldl_den x3 l, List.map_cons, List.prod_cons, mul_assoc]

/-- **Horner's rule for a fold that may fail, read backwards.**

    * In words: let `f acc t` be a step that, when it succeeds with `r`, guarantees `Q t` and
      `r = acc · x2 + T t`. If the right fold of `f` over `L` from `0` succeeds with `fe`, then
      every entry of `L` satisfies `Q`, and `fe = Σ_{i < |L|} x2^i · T(L[i])`.
    * Hypotheses: `hf`, the shape of one successful step.
    * Does not say: anything for a fold that fails.
    * Proof: induction on `L`. The fold over `a :: l` is the fold over `l`, then the step at `a`
      (`List.foldrM_cons`); both succeed. The sum over `|l| + 1` indices splits off index `0`
      (`Finset.sum_range_succ'`), the rest is `x2` times the sum for `l`. -/
theorem fEval_horner {α : Type} (f : Fr p → α → Except Fault (Fr p)) (Q : α → Prop)
    (T : α → Fr p) (x2 : Fr p) (hf : ∀ acc t r, f acc t = .ok r → Q t ∧ r = acc * x2 + T t) :
    ∀ (L : List α) (fe : Fr p), L.foldrM (fun t acc => f acc t) 0 = .ok fe →
      (∀ t ∈ L, Q t) ∧ fe = ∑ i ∈ Finset.range L.length, x2 ^ i * (L.map T).getD i 0
  | [], fe, h => by
      simp only [List.foldrM_nil, pure, Except.pure, Except.ok.injEq] at h
      simp [← h]
  | a :: l, fe, h => by
      rw [List.foldrM_cons] at h
      cases hl : l.foldrM (fun t acc => f acc t) 0 with
      | error e => rw [hl] at h; cases h
      | ok v =>
        rw [hl] at h
        obtain ⟨hQa, hfe⟩ := hf v a fe h
        obtain ⟨hQl, hv⟩ := fEval_horner f Q T x2 hf l v hl
        refine ⟨fun t ht => ?_, ?_⟩
        · rcases List.mem_cons.mp ht with rfl | ht
          · exact hQa
          · exact hQl t ht
        · rw [hfe, hv, List.length_cons, Finset.sum_range_succ', Finset.sum_mul]
          simp only [List.map_cons, List.getD_cons_succ, List.getD_cons_zero, pow_zero, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          ring

/-- **Code lemma 4 (`fEval`).**

    * In words: if `fEval ps qe us x2 x3` returns `fe` (with one evaluation vector and one `u` per
      set), then for every set `i`, `x3` is not among its points, the points are distinct and there
      are as many evaluations as points; and
      `fe = Σ_{i < m} x2^i · (u_i − interpAt ps[i] qe[i] x3) · (Π_{z ∈ ps[i]} (x3 − z))⁻¹`.
    * Hypotheses: `hq`, `hu` (sizes; without them the zip truncates); `h`.
    * Does not say: anything for runs that fail (the division by zero panics, `MultiOpen.lean:479`).
    * Proof: `List.foldlM_reverse`, induction on the zipped list (`fEval_horner`), code lemma 3
      at each set, `invert` is `none` exactly at `0`, and a product is `0` when a factor is. -/
theorem fEval_sound (ps qe : Array (Array (Fr p))) (us : List (Fr p)) (x2 x3 fe : Fr p)
    (hq : qe.size = ps.size) (hu : us.length = ps.size)
    (h : MultiPrepare.fEval ps qe us x2 x3 = .ok fe) :
    (∀ i < ps.size, x3 ∉ (ps.getD i #[]).toList ∧ (ps.getD i #[]).toList.Nodup ∧
        (ps.getD i #[]).size = (qe.getD i #[]).size) ∧
      fe = ∑ i ∈ Finset.range ps.size, x2 ^ i *
        ((us.getD i 0 - interpAt (ps.getD i #[]) (qe.getD i #[]) x3) *
          (((ps.getD i #[]).toList.map (x3 - ·)).prod)⁻¹) := by
  -- Strategy: `fEval` folds from the left over the reversed zip, which is the right fold over
  -- the zip (`List.foldlM_reverse`). One step succeeds only if the interpolation succeeds (code
  -- lemma 3: distinct points, one value per point, the value `interpAt`) and the denominator
  -- `Π (x3 − z)` is invertible, i.e. not `0`, i.e. `x3` is none of the points. Horner
  -- (`fEval_horner`) then gives the sum over the zip, and the zip's entry `i` is
  -- `((ps[i], qe[i]), us[i])` because the three lengths agree (`hq`, `hu`).
  unfold MultiPrepare.fEval at h
  rw [List.foldlM_reverse] at h
  have key := fEval_horner _
    (fun t : (Array (Fr p) × Array (Fr p)) × Fr p =>
      x3 ∉ t.1.1.toList ∧ t.1.1.toList.Nodup ∧ t.1.1.size = t.1.2.size)
    (fun t => (t.2 - interpAt t.1.1 t.1.2 x3) * ((t.1.1.toList.map (x3 - ·)).prod)⁻¹) x2
    ?step _ fe h
  case step =>
    -- One step: the interpolation, its value, then the inverse of the denominator.
    rintro acc ⟨⟨P, E⟩, u⟩ r hr
    cases hL : lagrangeInterpolate P E with
    | error e => simp [hL, bind, Except.bind] at hr
    | ok c =>
      cases hE : evalPolynomial numThreads c x3 with
      | error e => simp [hL, hE, bind, Except.bind] at hr
      | ok yv =>
        obtain ⟨hnd, hsz, hyv⟩ := lagrangeInterpolate_sound P E c x3 yv hL hE
        have hden : P.foldl (fun a q => a * (x3 - q)) 1 = (P.toList.map (x3 - ·)).prod := by
          rw [← Array.foldl_toList, fEval_foldl_den, one_mul]
        simp only [hL, hE, bind, Except.bind, hden, invert] at hr
        by_cases hD : (P.toList.map (x3 - ·)).prod = 0
        · simp [hD, throw, throwThe, MonadExceptOf.throw] at hr
        · simp only [hD, ite_false, pure, Except.pure, Except.ok.injEq] at hr
          refine ⟨⟨fun hx => hD (List.prod_eq_zero (List.mem_map.mpr ⟨x3, hx, sub_self x3⟩)),
            hnd, hsz⟩, ?_⟩
          rw [← hr, hyv]
  obtain ⟨hQ, hfe⟩ := key
  -- The zip has `ps.size` entries, entry `i` is `((ps[i], qe[i]), us[i])`.
  have hlen : ((ps.toList.zip qe.toList).zip us).length = ps.size := by simp [hq, hu]
  have hget : ∀ i (hi : i < ps.size), ((ps.toList.zip qe.toList).zip us)[i]'(hlen ▸ hi) =
      ((ps.getD i #[], qe.getD i #[]), us.getD i 0) := by
    intro i hi
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_eq_getElem hi,
      Array.getElem?_eq_getElem (hq ▸ hi), List.getElem?_eq_getElem (hu ▸ hi)]
  refine ⟨fun i hi => ?_, ?_⟩
  · have hm := List.getElem_mem (l := (ps.toList.zip qe.toList).zip us) (hlen ▸ hi)
    rw [hget i hi] at hm
    exact hQ _ hm
  · rw [hfe, hlen]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < ps.size := Finset.mem_range.mp hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (hlen ▸ hi'),
      hget i hi']
    rfl

end Midfall.Security.Opening
