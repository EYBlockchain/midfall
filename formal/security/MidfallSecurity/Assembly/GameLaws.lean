import MidfallSecurity.Assembly.Game
import MidfallSecurity.Assembly.SoundCore
import MidfallSecurity.Assembly.AbsSound
import MidfallSecurity.Opening.Pairing
import MidfallSecurity.Assembly.OpeningDeg
import MidfallSecurity.Assembly.OpeningOutcome
import MidfallSecurity.Assembly.OpeningExplain
import MidfallSecurity.Assembly.OpeningLength
import MidfallSecurity.Assembly.ChallengesRoundtrip
import MidfallSecurity.Assembly.SoundCoreAux
import MidfallSecurity.Abstract.RefinementZeroSafe
import MidfallSecurity.Opening.Guard

/-!
# Assembly.GameLaws: independent laws for the Reference `ChainProtocol`

Part of W7.G2b: the laws of `ChainProtocol.Laws` for `refProtocol` that do not depend on the
missing schedule-shape field of C25.  This file proves:
* `ValidCoeffs` agreement of two representations under `τ`, and the `diff_root` law for
  `coeffDiff` (a non-zero difference of two valid explanations commits to zero, hence vanishes at
  `τ`, and has degree below `N`);
* the `bad_count` law of the concrete pending records (`badPending` and `soundPending`), directly
  from `badSets_small`.
-/

set_option autoImplicit false

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Abstract Polynomial Midfall.Security.Opening

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ## Explanations of a bundle -/

/-- Two valid coefficient lists for the same bundle have the same length. -/
theorem validCoeffs_length_eq {N : ℕ} {τ : Fr p} {m : RefBundle p G₁}
    {e e' : RefCoeffs p} (h1 : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e)
    (h2 : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e') :
    e.length = e'.length := by
  induction m generalizing e e' with
  | nil =>
    -- `ValidCoeffs [] e` forces `e = []`
    have he1 : e = [] := by
      cases e with
      | nil => rfl
      | cons _ _ => simp [ValidCoeffs] at h1
    have he2 : e' = [] := by
      cases e' with
      | nil => rfl
      | cons _ _ => simp [ValidCoeffs] at h2
    rw [he1, he2]
  | cons m ms ih =>
    cases m with
    | g1 Q =>
      cases e with
      | nil => simp [ValidCoeffs] at h1
      | cons a as =>
        cases e' with
        | nil => simp [ValidCoeffs] at h2
        | cons a' as' =>
          simp only [ValidCoeffs] at h1 h2
          simp only [List.length_cons]
          rw [ih h1.2.2 h2.2.2]
    | fr s =>
      cases e with
      | nil => simp [ValidCoeffs] at h1
      | cons a as =>
        cases e' with
        | nil => simp [ValidCoeffs] at h2
        | cons a' as' =>
          simp only [ValidCoeffs] at h1 h2
          simp only [List.length_cons]
          rw [ih h1.2 h2.2]

/-- At every position of a valid bundle, the two valid explanations have the same evaluation
    under `τ`. -/
theorem validCoeffs_getD_eval_eq {N : ℕ} {τ : Fr p} {m : RefBundle p G₁}
    {e e' : RefCoeffs p} (h1 : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e)
    (h2 : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e')
    {i : ℕ} (hi : i < e.length) :
    (e.getD i 0).eval τ = (e'.getD i 0).eval τ := by
  induction m generalizing e e' i with
  | nil =>
    have he1 : e = [] := by
      cases e with
      | nil => rfl
      | cons _ _ => simp [ValidCoeffs] at h1
    subst he1
    simp at hi
  | cons m ms ih =>
    cases m with
    | g1 Q =>
      cases e with
      | nil => simp at hi
      | cons a as =>
        cases e' with
        | nil => simp [ValidCoeffs] at h2
        | cons a' as' =>
          simp only [ValidCoeffs] at h1 h2
          cases i with
          | zero =>
            simp only [List.getD_cons_zero]
            have hq : commit (P := P) τ a = commit (P := P) τ a' := by
              rw [← h1.2.1, ← h2.2.1]
            exact (Midfall.Security.Opening.commit_eq_iff (P := P) τ a a').mp hq
          | succ i =>
            simp only [List.getD_cons_succ]
            exact ih h1.2.2 h2.2.2 (by simpa using hi)
    | fr s =>
      cases e with
      | nil => simp at hi
      | cons a as =>
        cases e' with
        | nil => simp [ValidCoeffs] at h2
        | cons a' as' =>
          simp only [ValidCoeffs] at h1 h2
          cases i with
          | zero =>
            simp only [List.getD_cons_zero, h1.1, h2.1, eval_zero]
          | succ i =>
            simp only [List.getD_cons_succ]
            exact ih h1.2 h2.2 (by simpa using hi)

/-- At every position of a valid bundle, the coefficient polynomial has degree `< N`. -/
theorem validCoeffs_getD_natDegree_lt {N : ℕ} {τ : Fr p} {m : RefBundle p G₁}
    {e : RefCoeffs p} (h : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e)
    (hN : 0 < N) {i : ℕ} (hi : i < e.length) :
    (e.getD i 0).natDegree < N := by
  induction m generalizing e i with
  | nil =>
    have he : e = [] := by
      cases e with
      | nil => rfl
      | cons _ _ => simp [ValidCoeffs] at h
    subst he
    simp at hi
  | cons m ms ih =>
    cases m with
    | g1 Q =>
      cases e with
      | nil => simp at hi
      | cons a as =>
        simp only [ValidCoeffs] at h
        cases i with
        | zero => simpa using h.1
        | succ i =>
          simp only [List.getD_cons_succ]
          exact ih h.2.2 (by simpa using hi)
    | fr s =>
      cases e with
      | nil => simp at hi
      | cons a as =>
        simp only [ValidCoeffs] at h
        cases i with
        | zero =>
          simp only [List.getD_cons_zero, h.1, natDegree_zero]
          exact hN
        | succ i =>
          simp only [List.getD_cons_succ]
          exact ih h.2 (by simpa using hi)

/-- **A non-zero difference of two valid explanations is non-zero.** -/
theorem coeffDiff_ne_zero {N : ℕ} {τ : Fr p} {m : RefBundle p G₁}
    {e e' : RefCoeffs p} (h1 : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e)
    (h2 : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e') (hne : e ≠ e') :
    coeffDiff e e' ≠ 0 := by
  have hlen := validCoeffs_length_eq h1 h2
  have hex : ∃ i, i < max e.length e'.length ∧ e.getD i 0 ≠ e'.getD i 0 := by
    by_contra hno
    push_neg at hno
    apply hne
    apply List.ext_getElem
    · rw [hlen]
    · intro i hi1 hi2
      have hget : e.getD i 0 = e'.getD i 0 := hno i (by omega)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
        List.getElem?_eq_getElem hi2, Option.getD_some] using hget
  unfold coeffDiff
  rw [dif_pos hex]
  intro hzero
  have hnei := (Classical.choose_spec hex).2
  exact hnei (sub_eq_zero.mp hzero)

/-- **The difference of two valid explanations vanishes at `τ`.** -/
theorem coeffDiff_eval_eq_zero {N : ℕ} {τ : Fr p} {m : RefBundle p G₁}
    {e e' : RefCoeffs p} (h1 : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e)
    (h2 : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e') :
    (coeffDiff e e').eval τ = 0 := by
  have hlen := validCoeffs_length_eq h1 h2
  unfold coeffDiff
  split_ifs with hex
  · set i := hex.choose
    have hi := (Classical.choose_spec hex).1
    have hilt : i < e.length := by omega
    have hev := validCoeffs_getD_eval_eq h1 h2 hilt
    simp only [eval_sub]
    rw [hev, sub_self]
  · simp

/-- **The difference of two valid explanations has degree below `N`.** -/
theorem coeffDiff_natDegree_lt {N : ℕ} {τ : Fr p} {m : RefBundle p G₁}
    {e e' : RefCoeffs p} (h1 : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e)
    (h2 : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e') (hN : 0 < N) :
    (coeffDiff e e').natDegree < N := by
  have hlen := validCoeffs_length_eq h1 h2
  unfold coeffDiff
  split_ifs with hex
  · set i := hex.choose
    have hi := (Classical.choose_spec hex).1
    have hilt : i < e.length := by omega
    have hda := validCoeffs_getD_natDegree_lt h1 hN hilt
    have hilt' : i < e'.length := by rw [← hlen]; exact hilt
    have hdb := validCoeffs_getD_natDegree_lt h2 hN hilt'
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hda hdb)
  · rw [natDegree_zero]
    exact hN

/-! ## Flattening valid bundles into Core's `Reps` -/

/-- A valid coefficient list has one entry per message. -/
theorem validCoeffs_length {N : ℕ} {τ : Fr p} {m : RefBundle p G₁} {e : RefCoeffs p}
    (h : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e) :
    m.length = e.length := by
  induction m generalizing e with
  | nil => cases e <;> simp [ValidCoeffs] at *
  | cons m ms ih =>
    cases e with
    | nil => simp [ValidCoeffs] at h
    | cons a as =>
      cases m with
      | g1 Q =>
        simp only [ValidCoeffs, List.length_cons] at h ⊢
        rw [ih h.2.2]
      | fr x =>
        simp only [ValidCoeffs, List.length_cons] at h ⊢
        rw [ih h.2]

/-- Validity is preserved by concatenating message/coefficient bundles. -/
theorem validCoeffs_append {N : ℕ} {τ : Fr p} {m₁ m₂ : RefBundle p G₁}
    {e₁ e₂ : RefCoeffs p}
    (h₁ : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m₁ e₁)
    (h₂ : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m₂ e₂) :
    ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ (m₁ ++ m₂) (e₁ ++ e₂) := by
  induction m₁ generalizing e₁ with
  | nil =>
    cases e₁ with
    | nil => simpa [ValidCoeffs] using h₂
    | cons a as => simp [ValidCoeffs] at h₁
  | cons m ms ih =>
    cases e₁ with
    | nil => simp [ValidCoeffs] at h₁
    | cons a as =>
      cases m with
      | g1 Q =>
        simp only [List.cons_append, ValidCoeffs] at h₁ ⊢
        exact ⟨h₁.1, h₁.2.1, ih h₁.2.2⟩
      | fr x =>
        simp only [List.cons_append, ValidCoeffs] at h₁ ⊢
        exact ⟨h₁.1, ih h₁.2⟩

/-- Protocol validity on a list of bundles is validity of their flattening. -/
theorem validCoeffs_flatten {N : ℕ} {τ : Fr p} (mss : List (RefBundle p G₁))
    (ess : List (RefCoeffs p)) (hlen : mss.length = ess.length)
    (hv : ∀ (j : ℕ) (hj : j < mss.length) (he : j < ess.length),
      ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ mss[j] ess[j]) :
    ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ
      (flatBundles mss) (List.flatten ess) := by
  induction mss generalizing ess with
  | nil =>
    cases ess with
    | nil => trivial
    | cons e es => simp at hlen
  | cons m mss ih =>
    cases ess with
    | nil => simp at hlen
    | cons e es =>
      have htail : mss.length = es.length := by simpa using hlen
      change ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ
        (m ++ flatBundles mss) (e ++ List.flatten es)
      apply validCoeffs_append
      · have h0 := hv 0 (by simp) (by simp)
        change ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e at h0
        exact h0
      · apply ih es htail
        intro j hj he
        have hnext := hv (j + 1) (by simp; omega) (by simp; omega)
        change ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ mss[j] es[j] at hnext
        exact hnext

/-- Protocol validity on bundles gives a flat valid coefficient list. -/
theorem refProtocol_valid_flat (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ)
    (L : Layers p G₁ G₂ Gₜ)
    (accepts : Fr p → Array (Fr p) → List (RefBundle p G₁) → List (Fr p) → Prop)
    (shape : ℕ → List WireSlot := fun _ => [])
    (τ : Fr p) (mss : List (RefBundle p G₁))
    (ess : List (RefCoeffs p))
    (hV : (refProtocol E F vk C N L accepts shape).Valid τ mss ess) :
    ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ
      (flatBundles mss) (List.flatten ess) := by
  apply validCoeffs_flatten mss ess hV.1
  intro j hj he
  exact hV.2 j hj he

/-- At a valid position, the coefficient polynomial explains a point, or is zero at a scalar. -/
theorem validCoeffs_getD_rep {N : ℕ} {τ : Fr p} {m : RefBundle p G₁} {e : RefCoeffs p}
    (h : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e)
    {i : ℕ} (hi : i < m.length) :
    match m.get ⟨i, hi⟩ with
    | .g1 Q => Q = commit (P := P) τ (e.getD i 0)
    | .fr _ => e.getD i 0 = 0 := by
  induction m generalizing e i with
  | nil => simp at hi
  | cons m ms ih =>
    cases e with
    | nil => simp [ValidCoeffs] at h
    | cons a as =>
      cases i with
      | zero =>
        cases m with
        | g1 Q => simpa [ValidCoeffs] using h.2.1
        | fr x => simpa [ValidCoeffs] using h.1
      | succ i =>
        cases m with
        | g1 Q =>
          simp only [ValidCoeffs] at h
          simpa using ih h.2.2 (by simpa using hi)
        | fr x =>
          simp only [ValidCoeffs] at h
          simpa using ih h.2 (by simpa using hi)

/-- Turn a flat valid coefficient list into Core's representation family. -/
theorem pointPolyOf_natDegree_lt {N : ℕ} (ms : List (Msg (Fr p) G₁))
    (polys : ℕ → Polynomial (Fr p)) (hN : 0 < N)
    (hdeg : ∀ i, (polys i).natDegree < N) (Q : G₁) :
    (pointPolyOf ms polys Q).natDegree < N := by
  classical
  unfold pointPolyOf
  split_ifs
  · exact hdeg _
  · simpa using hN


/-! ## The `diff_root` and `bad_count` laws of `refProtocol` -/

/-- **`diff_root` for the Reference protocol**: two valid explanations of one bundle differ by a
    non-zero polynomial vanishing at `τ`, of degree below `N`; for `D` with `N ≤ D + 1` its
    degree is at most `D`. -/
theorem refProtocol_diff_root (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ)
    (L : Layers p G₁ G₂ Gₜ)
    (accepts : Fr p → Array (Fr p) → List (RefBundle p G₁) → List (Fr p) → Prop)
    (shape : ℕ → List WireSlot := fun _ => [])
    {D : ℕ} (hN : 0 < N) (hD : N ≤ D + 1) :
    ∀ (τ : Fr p) (m : RefBundle p G₁) (e e' : RefCoeffs p),
      (refProtocol E F vk C N L accepts shape).valid τ m e →
      (refProtocol E F vk C N L accepts shape).valid τ m e' → e ≠ e' →
      (refProtocol E F vk C N L accepts shape).diff m e e' ≠ 0 ∧
        ((refProtocol E F vk C N L accepts shape).diff m e e').eval τ = 0 ∧
        ((refProtocol E F vk C N L accepts shape).diff m e e').natDegree ≤ D := by
  intro τ m e e' h1 h2 hne
  change ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e at h1
  change ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e' at h2
  have hdiff : (refProtocol E F vk C N L accepts shape).diff m e e' = coeffDiff e e' := rfl
  rw [hdiff]
  refine ⟨coeffDiff_ne_zero h1 h2 hne, coeffDiff_eval_eq_zero h1 h2, ?_⟩
  have hlt := coeffDiff_natDegree_lt (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
    (P := P) h1 h2 hN
  omega

/-- **`bad_count` for the Reference protocol of a concrete pending record**: with `L` built from
    `soundPending base`, the `j`-th bad set is `Assembly.badSet` on the flattened bundles, so its
    count is at most `roundDegree E C F N j`. -/
theorem refProtocol_bad_count (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (C : Circuit (Fr p)) (N : ℕ)
    (accepts : Fr p → Array (Fr p) → List (RefBundle p G₁) → List (Fr p) → Prop)
    (shape : ℕ → List WireSlot := fun _ => [])
    (j : ℕ) (s : Array (Fr p)) (ms : List (RefBundle p G₁))
    (es : List (RefCoeffs p)) (ch : List (Fr p)) :
    AtMost
      ((refProtocol E F vk C N
        (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
          base)) accepts shape).bad j s ms es ch)
      (roundDegree (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F N j) := by
  simpa only [refProtocol, Layers.ofLayers, soundPending] using
    (badSets_small (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk N s j (flatBundles ms) (polyEnv es) ch)


/-! ## Degree of the opening residual and error polynomial -/

/-- **Degree of the opening residual**: at most `N` when every coefficient polynomial has degree
    below `N` and the key holds. -/
theorem openingResidual_natDegree_le (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p))
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p))
    (ch : Challenges (Fr p)) (hK : KeyOf (P := P) C F τ N vk)
    (hdeg : ∀ i, (polys i).natDegree < N) :
    (openingResidual (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk inst N ms polys ch).natDegree ≤ N := by
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  unfold openingResidual
  dsimp only
  have hg := openingGrouped_x3Guard (P := P) E C F vk τ N inst ms polys
    (challengeList vk ch) hK hdeg
  obtain ⟨-, hpoly, hf, -⟩ := hg
  have hwp := pointPolyOf_natDegree_lt (p := p) (G₁ := G₁) ms polys hN hdeg
    (Abstract.Abs.parse vk F ms).pi
  exact Midfall.Security.Opening.natDegree_residual_le _ _ _ _ _ _ _ _ N hpoly hf hwp

/-- **Degree of the error polynomial**: at most `N` on consistent opening claims and on a
    commitment collision, for coefficient polynomials of degree below `N` under a key. -/
theorem openingErrPoly_natDegree_le (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p))
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p))
    (ch : Challenges (Fr p)) (hK : KeyOf (P := P) C F τ N vk)
    (hdeg : ∀ i, (polys i).natDegree < N) :
    (openingErrPoly (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk inst N ms polys ch).natDegree ≤ N := by
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  unfold openingErrPoly
  dsimp only
  split
  · exact openingResidual_natDegree_le E C F vk τ N inst ms polys ch hK hdeg
  · rename_i ids hids
    split
    · exact openingResidual_natDegree_le E C F vk τ N inst ms polys ch hK hdeg
    · rename_i claims hclaims
      split_ifs with h
      · unfold claimCollisionDiff
        have hq : ∀ k, (queryPoly C F vk (chOfPrefix C.cs (challengeList vk ch)) polys ids k).natDegree < N :=
          fun k => queryPoly_natDegree_lt C F vk hK (chOfPrefix C.cs (challengeList vk ch)) polys ids
            hN hdeg k
        have h1 := hq (Classical.choice h).k
        have h2 := hq (Classical.choice h).k'
        exact (natDegree_sub_le _ _).trans (max_le (le_of_lt h1) (le_of_lt h2))
      · exact openingResidual_natDegree_le E C F vk τ N inst ms polys ch hK hdeg

/-- Turn a flat valid coefficient list into Core's representation family. -/
noncomputable def repsOfValidCoeffs {N : ℕ} {τ : Fr p} {m : RefBundle p G₁}
    {e : RefCoeffs p} (h : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e)
    (hN : 0 < N) : Reps (P := P) τ N m :=
  fun i =>
    match hm : m.get i with
    | .g1 Q =>
      { poly := e.getD i 0
        deg := validCoeffs_getD_natDegree_lt h hN (by rw [← validCoeffs_length h]; exact i.2)
        eq := by
          have hr := validCoeffs_getD_rep h i.2
          rw [hm] at hr
          exact hr }
    | .fr _ => PUnit.unit

/-- The constructed `Reps` reads exactly the supplied coefficient list. -/
theorem repsOfValidCoeffs_poly {N : ℕ} {τ : Fr p} {m : RefBundle p G₁}
    {e : RefCoeffs p} (h : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e)
    (hN : 0 < N) (i : ℕ) :
    (repsOfValidCoeffs h hN).poly i = e.getD i 0 := by
  induction m generalizing e i with
  | nil =>
    cases e with
    | nil => simp [Reps.poly, repsOfValidCoeffs]
    | cons a as => simp [ValidCoeffs] at h
  | cons m ms ih =>
    cases e with
    | nil => simp [ValidCoeffs] at h
    | cons a as =>
      cases m with
      | g1 Q =>
        cases i with
        | zero =>
          simp only [Reps.poly, repsOfValidCoeffs, RepOf.poly?, List.get_eq_getElem,
            List.getElem_cons_zero]
          simp
        | succ i =>
          have ht := ih h.2.2 i
          simpa [Reps.poly, repsOfValidCoeffs, RepOf.poly?, List.get_eq_getElem,
            List.getElem_cons_succ] using ht
      | fr x =>
        cases i with
        | zero =>
          simp only [Reps.poly, repsOfValidCoeffs, RepOf.poly?, List.get_eq_getElem,
            List.getElem_cons_zero]
          simp [h.1]
        | succ i =>
          have ht := ih h.2 i
          simpa [Reps.poly, repsOfValidCoeffs, RepOf.poly?, List.get_eq_getElem,
            List.getElem_cons_succ] using ht

/-- The Reference game extractor is Core's extractor on the flattened valid explanations. -/
theorem refExtract_eq_extract {N : ℕ} {τ : Fr p} {m : RefBundle p G₁} {e : RefCoeffs p}
    (h : ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e) (hN : 0 < N)
    (C : Circuit (Fr p)) (s : Array (Fr p)) (mss : List (RefBundle p G₁))
    (ess : List (RefCoeffs p)) (hm : m = flatBundles mss) (he : e = List.flatten ess) :
    refExtract C s mss ess = extract (P := P) C τ N m (repsOfValidCoeffs h hN) := by
  subst m
  subst e
  have had : (refExtract C s mss ess).advice =
      (extract (P := P) C τ N (flatBundles mss) (repsOfValidCoeffs h hN)).advice := by
    funext c i
    simp only [refExtract, extract]
    cases hpos : advicePos C.cs c with
    | none => rfl
    | some j =>
      simp only [hpos]
      congr 1
      change flatPolyAt mss ess j = (repsOfValidCoeffs h hN).poly j
      by_cases hj : j < (flatBundles mss).length
      · rw [flatPolyAt, if_pos hj, repsOfValidCoeffs_poly]
      · rw [flatPolyAt, if_neg hj, Reps.poly, dif_neg hj]
  change Assignment.mk (refExtract C s mss ess).advice =
    Assignment.mk (extract (P := P) C τ N (flatBundles mss)
      (repsOfValidCoeffs h hN)).advice
  rw [had]

/-- **The validity-bounded `errDeg` law for `refProtocol` at `D = N`**: for modular coefficient
    bundles valid under `τ`, the opening error polynomial has degree at most `N`.  This is the
    corrected form of `ChainProtocol.Laws.errDeg` (proposal C33): the unconditional statement is
    false for arbitrary coefficient lists. -/
theorem refProtocol_errDeg (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ)
    (accepts : Fr p → Array (Fr p) → List (RefBundle p G₁) → List (Fr p) → Prop)
    (shape : ℕ → List WireSlot := fun _ => [])
    (τ : Fr p) (hK : KeyOf (P := P) C F τ N vk) :
    ∀ (s : Array (Fr p)) (ms : List (RefBundle p G₁)) (es : List (RefCoeffs p))
      (ch : List (Fr p)),
      (refProtocol E F vk C N
        (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
          (P := P) base)) accepts shape).Valid τ ms es →
      ((refProtocol E F vk C N
        (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
          (P := P) base)) accepts shape).errPoly s ms es ch).natDegree ≤ N := by
  intro s ms es ch hV
  have hflat := refProtocol_valid_flat E F vk C N _ accepts shape τ ms es hV
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  let ρ := repsOfValidCoeffs hflat hN
  have hdeg : ∀ i, (polyEnv es i).natDegree < N := by
    intro i
    change ((List.flatten es).getD i 0).natDegree < N
    rw [← repsOfValidCoeffs_poly hflat hN i]
    exact repsPoly_natDegree_lt hK ρ i
  exact openingErrPoly_natDegree_le E C F vk τ N s (flatBundles ms) (polyEnv es)
    (challengesOfList E F vk ch) hK hdeg


/-! ## The Reference acceptance predicate and the pairing law -/

/-- **Acceptance of a Reference game run.**  `s` are the public inputs, `mss` the round bundles,
    `ch` the raw chain challenges.  The chain challenges are the digest reductions of the blocks
    and `challengesOfList` converts them to the abstract challenge record. -/
structure RefAccepts (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p))
    (shape : ℕ → List WireSlot) (s : Array (Fr p)) (mss : List (RefBundle p G₁))
    (ch : List (Fr p)) : Prop where
  inputs_le : s.size ≤ C.n
  inputs_lt : s.size < 2 ^ 31
  scheduled : (flatBundles mss).map Msg.slot = schedule vk F
  bundleShape : ∀ (j : ℕ) (hj : j < mss.length), mss[j].map Msg.slot = shape j
  prefixAligned : ∀ j < squeezeCount vk F,
    flatBundles (mss.take (j + 1)) = squeezeMsgPrefix vk F j (flatBundles mss)
  challenges : ch = chainFields (p := p) H ByteArray.empty (blocks E vk F s (flatBundles mss))
  verifies : verifyVia (Gₜ := Gₜ) zeroSafePartials E H F params vk s
    (msgsWire E (flatBundles mss)) = .ok ()

/-- The verifyVia acceptance predicate of `RefAccepts` packaged for the `ChainProtocol` field
    (proposal C34): this version of the Reference laws reads the setup secret `τ` only through
    `Valid`/`KeyOf`, so the predicate itself is independent of `τ`. -/
def refAcceptsPred (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p))
    (shape : ℕ → List WireSlot) :
    Fr p → Array (Fr p) → List (RefBundle p G₁) → List (Fr p) → Prop :=
  fun _ => RefAccepts E H F params vk C shape

/-- The raw chain challenges reconstruct the abstract challenge record. -/
theorem challengesOfList_chainFields (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (s : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    challengesOfList E F vk (chainFields (p := p) H ByteArray.empty (blocks E vk F s ms)) =
      Abstract.Abs.challenges H E F vk s ms := by
  rw [chainFields_eq_map_chainDigests]
  rfl

/-- **The `pairing` law for the Reference game acceptance predicate**, conditional on the
    schedule and fixed-commitment size (C28/C29); no later C30-C32 condition is needed.  The
    `ClaimInconsistent` branch is covered by the third disjunct of `Outcome` (C32): the chosen
    difference of two query polynomials has equal commitments, hence vanishes at `τ`. -/
theorem refProtocol_pairing
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (C : Circuit (Fr p)) (N : ℕ) (shape : ℕ → List WireSlot) (τ : Fr p)
    (hE : EnvOk E F) (hs : SrsOf (P := P) τ params) (hK : KeyOf (P := P) C F τ N vk) :
    ∀ (s : Array (Fr p)) (ms : List (RefBundle p G₁)) (es : List (RefCoeffs p))
      (ch : List (Fr p)),
      (refProtocol E F vk C N
        (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
          (P := P) base)) (refAcceptsPred E H F params vk C shape) shape).Valid τ ms es →
      RefAccepts E H F params vk C shape s ms ch →
      ((refProtocol E F vk C N
        (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
          (P := P) base)) (refAcceptsPred E H F params vk C shape) shape).errPoly
          s ms es ch).eval τ = 0 := by
  classical
  intro s mss ess ch hV hacc
  have hflat := refProtocol_valid_flat E F vk C N _ (refAcceptsPred E H F params vk C shape) shape
    τ mss ess hV
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  let ρ : Reps (P := P) τ N (flatBundles mss) := repsOfValidCoeffs hflat hN
  have hpoly : polyEnv ess = ρ.poly := by
    funext i
    exact (repsOfValidCoeffs_poly hflat hN i).symm
  obtain ⟨V, hA0⟩ := verifyVia_zeroSafe_refines_abs E H F params vk τ hE hK.shape hs
    s (flatBundles mss) hacc.inputs_lt hacc.scheduled hacc.verifies
  let chA : Challenges (Fr p) := challengesOfList E F vk ch
  have hchAbs : chA = Abstract.Abs.challenges H E F vk s (flatBundles mss) := by
    dsimp only [chA]
    rw [hacc.challenges]
    exact challengesOfList_chainFields E H F vk s (flatBundles mss)
  have hA : Abstract.Abs.AcceptsZS E F vk τ chA s
      (Abstract.Abs.parse vk F (flatBundles mss)) V := by
    rw [hchAbs]
    exact hA0
  let chPrefix : List (Fr p) := challengeList vk chA
  have hch : chA = chOfPrefix C.cs chPrefix := by
    dsimp only [chPrefix]
    rw [hchAbs]
    exact (chOfPrefix_challengeList_of_abs H E F vk s (flatBundles mss) hK.cs).symm
  have hqLimbs := quotientLimbsC_eq_of_keyOf (P := P) hK
  have hExp : ExplainedAbs (P := P) τ N V.queries
      (claimPoly V.queries (fun k => queryPoly C F vk chA ρ.poly V.ids.toList k)) :=
    explainedAbs_opening hK (le_of_eq hK.fixedSize) hqLimbs hA ρ hacc.scheduled rfl
  have hfc : (Abstract.Abs.parse vk F (flatBundles mss)).fCom =
      commit (P := P) τ (ρ.poly (idxFCom vk F)) :=
    fCom_eq_commit_poly hK ρ hacc.scheduled rfl
  have hpi : (Abstract.Abs.parse vk F (flatBundles mss)).pi =
      commit (P := P) τ (pointPolyOf (flatBundles mss) ρ.poly
        (Abstract.Abs.parse vk F (flatBundles mss)).pi) :=
    pi_eq_commit_pointPolyOf hK ρ hacc.scheduled rfl
  have hqlen : (Abstract.Abs.parse vk F (flatBundles mss)).qEvals.length = V.sets.length :=
    qEvals_length_eq_sets E vk chA s (flatBundles mss)
      (Abstract.Abs.parse vk F (flatBundles mss)) V hA hacc.scheduled rfl hK
  let nU : ℕ := (vk.cs.phases.map (phaseChallenges vk.cs)).sum
  let x3raw : Fr p := (ch.drop nU).getD 8 0
  have hx3 : chA.x3 = x3Of F E.field x3raw := by
    rfl
  let polyOf := claimPoly V.queries (fun k => queryPoly C F vk chA ρ.poly V.ids.toList k)
  let fp := ρ.poly (idxFCom vk F)
  let wp := pointPolyOf (flatBundles mss) ρ.poly
    (Abstract.Abs.parse vk F (flatBundles mss)).pi
  have hErr : openingErrPoly E C F vk s N (flatBundles mss) (polyEnv ess) chA =
      openingErrPoly E C F vk s N (flatBundles mss) ρ.poly chA := by
    rw [hpoly]
  change (openingErrPoly E C F vk s N (flatBundles mss) (polyEnv ess) chA).eval τ = 0
  rw [hErr]
  by_cases hcol : ClaimInconsistent V.queries
      (fun k => queryPoly C F vk chA ρ.poly V.ids.toList k)
  · have hErrEq := openingErrPoly_eq_residualOrCollision E C F vk τ N s (flatBundles mss)
      (Abstract.Abs.parse vk F (flatBundles mss)) V chA chPrefix ρ.poly polyOf
      hA rfl hch rfl rfl
    rw [hErrEq, dif_pos hcol]
    let c := Classical.choice hcol
    have hk := (queryPoly_spec (P := P) hK (le_of_eq hK.fixedSize) hqLimbs hA ρ hacc.scheduled rfl
      c.k c.hk).2
    have hk' := (queryPoly_spec (P := P) hK (le_of_eq hK.fixedSize) hqLimbs hA ρ hacc.scheduled rfl
      c.k' c.hk').2
    have hcom : commit (P := P) τ
        (queryPoly C F vk chA ρ.poly V.ids.toList c.k) =
        commit (P := P) τ (queryPoly C F vk chA ρ.poly V.ids.toList c.k') := by
      rw [← hk, ← hk']
      exact c.com
    have heval := (Midfall.Security.Opening.commit_eq_iff (P := P) τ _ _).1 hcom
    change (queryPoly C F vk chA ρ.poly V.ids.toList c.k -
      queryPoly C F vk chA ρ.poly V.ids.toList c.k').eval τ = 0
    rw [Polynomial.eval_sub, heval, sub_self]
  · have hErrEq := openingErrPoly_eq_residual E C F vk τ N s (flatBundles mss)
      (Abstract.Abs.parse vk F (flatBundles mss)) V chA chPrefix ρ.poly polyOf fp wp x3raw
      hA rfl hch rfl rfl hcol rfl rfl hx3
    rw [hErrEq]
    exact Midfall.Security.Opening.opening_abs_residual_eval E F vk τ chA s
      (Abstract.Abs.parse vk F (flatBundles mss)) V hA x3raw hx3 N polyOf hExp fp wp
      hfc hpi hqlen


/-! ## The `core` law of `refProtocol` modulo C28--C31 and a prefix adapter -/

/-- **T3 for the Reference game (`ChainProtocol.Laws.core`), conditional on the missing
    C28--C31 hypotheses and one explicit prefix adapter.**  The adapter `hbadAlign` is W7.G3's
    remaining statement: it transports `Layers.BadChallenge` on flat verifier prefixes to the
    per-squeeze bundle/coefficient prefixes used by `ChainProtocol`.  All other hypotheses are
    either part of `RefAccepts` or the already exposed C29--C31 conditions; C32 is handled
    internally by `soundCore_of_pieces`. -/
theorem refProtocol_core
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (C : Circuit (Fr p)) (N : ℕ) (shape : ℕ → List WireSlot) (τ : Fr p)
    (hE : EnvOk E F) (hD : DeltaOf E C) (hs : SrsOf (P := P) τ params)
    (hK : KeyOf (P := P) C F τ N vk)
    (hbadAlign : ∀ (s : Array (Fr p)) (mss : List (RefBundle p G₁))
      (ess : List (RefCoeffs p)) (ch : List (Fr p))
      (ρ : Reps (P := P) τ N (flatBundles mss)) (chA : Challenges (Fr p)),
      (refProtocol E F vk C N
        (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
          (P := P) base)) (refAcceptsPred E H F params vk C shape) shape).Valid τ mss ess →
      RefAccepts E H F params vk C shape s mss ch →
      chA = challengesOfList E F vk ch → ρ.poly = polyEnv ess →
      (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
        (P := P) base)).BadChallenge E C F vk τ N s (flatBundles mss) ρ chA →
      ∃ (j : ℕ) (hj : j < ch.length), ch[j] ∈
        (refProtocol E F vk C N
          (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
            (P := P) base)) (refAcceptsPred E H F params vk C shape) shape).bad
          j s (mss.take (j + 1)) (ess.take (j + 1)) (ch.take j)) :
    ∀ (s : Array (Fr p)) (ms : List (RefBundle p G₁)) (es : List (RefCoeffs p))
      (ch : List (Fr p)),
      ms.length = (refProtocol E F vk C N
        (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
          (P := P) base)) (refAcceptsPred E H F params vk C shape) shape).k + 1 →
      ch.length = (refProtocol E F vk C N
        (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
          (P := P) base)) (refAcceptsPred E H F params vk C shape) shape).k →
      (refProtocol E F vk C N
        (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
          (P := P) base)) (refAcceptsPred E H F params vk C shape) shape).Valid τ ms es →
      RefAccepts E H F params vk C shape s ms ch →
      (refProtocol E F vk C N
        (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
          (P := P) base)) (refAcceptsPred E H F params vk C shape) shape).rel s ch
          ((refProtocol E F vk C N
            (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
              (P := P) base)) (refAcceptsPred E H F params vk C shape) shape).extract s ms es)
      ∨ (∃ (j : ℕ) (hj : j < ch.length), ch[j] ∈
        (refProtocol E F vk C N
          (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
            (P := P) base)) (refAcceptsPred E H F params vk C shape) shape).bad
          j s (ms.take (j + 1)) (es.take (j + 1)) (ch.take j))
      ∨ (refProtocol E F vk C N
        (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
          (P := P) base)) (refAcceptsPred E H F params vk C shape) shape).errPoly s ms es ch ≠ 0 := by
  classical
  intro s mss ess ch _ _ hV hacc
  have hflat := refProtocol_valid_flat E F vk C N _ (refAcceptsPred E H F params vk C shape) shape
    τ mss ess hV
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  let ρ : Reps (P := P) τ N (flatBundles mss) := repsOfValidCoeffs hflat hN
  have hpoly : polyEnv ess = ρ.poly := by
    funext i
    exact (repsOfValidCoeffs_poly hflat hN i).symm
  let chA : Challenges (Fr p) := challengesOfList E F vk ch
  have hchAbs : chA = Abstract.Abs.challenges H E F vk s (flatBundles mss) := by
    dsimp only [chA]
    rw [hacc.challenges]
    exact challengesOfList_chainFields E H F vk s (flatBundles mss)
  have hout := soundCore_of_pieces base E H F params vk τ N C hE hD hs hK
    s (flatBundles mss) ρ chA (Abstract.Abs.parse vk F (flatBundles mss)) hchAbs rfl
    hacc.inputs_le hacc.inputs_lt hacc.scheduled hacc.verifies
  rcases hout with hsat | hbad | hroot
  · left
    change C.Satisfied chA.user s (refExtract C s mss ess)
    rw [refExtract_eq_extract hflat hN C s mss ess rfl rfl]
    exact hsat
  · right; left
    exact hbadAlign s mss ess ch ρ chA hV hacc rfl hpoly.symm hbad
  · right; right
    change openingErrPoly (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk s N (flatBundles mss) (polyEnv ess) chA ≠ 0
    rw [hpoly]
    exact hroot.1


/-! ## The game round counts -/

/-- The user-challenge count of `Layers.Bad` equals the sum of per-phase challenge counts under
    `KeyShape`'s challenge-size field. -/
theorem uLenOf_eq_sum_phaseChallenges' {F : Type} (cs : ConstraintSystem F)
    (hs : cs.challengePhase.size = cs.numChallenges) :
    uLenOf cs = (cs.phases.map (fun ph => phaseChallenges cs ph)).sum := by
  simp only [uLenOf, userIdxOf, List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro ph _
  exact (phaseChallenges_eq_gen_length cs hs ph).symm

/-- The protocol's number of squeezes is the circuit's round count `roundsC` under `KeyOf`. -/
theorem squeezeCount_eq_roundsC (C : Circuit (Fr p)) (vk : VerifyingKey (Fr p) G₁)
    (F : Features) (hcs : vk.cs = C.cs)
    (hs : vk.cs.challengePhase.size = vk.cs.numChallenges) :
    squeezeCount vk F = roundsC (p := p) C := by
  have hs' : C.cs.challengePhase.size = C.cs.numChallenges := by simpa [hcs] using hs
  have hu : uLenOf C.cs = (C.cs.phases.map (fun ph => phaseChallenges C.cs ph)).sum :=
    uLenOf_eq_sum_phaseChallenges' C.cs hs'
  unfold squeezeCount Abstract.rounds roundsC
  rw [hcs]
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
  have hfix : (([(0, 1), (C.cs.lookups.size, 2),
      (permSets vk + ((helperCounts vk).map (· + 1)).sum, 1),
      (C.cs.trashcans.size, 1), (quotientLimbs vk F, 1),
      ((evalReads vk F).length, 2), (1, 1), (pointSetCount vk F, 1), (1, 0)] :
        List (ℕ × ℕ)).map Prod.snd).sum = 10 := by
    simp [List.sum_cons]
  rw [hfix, hu]

end Midfall.Security.Assembly
