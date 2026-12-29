import MidfallSecurity.Assembly.Game
import MidfallSecurity.Assembly.AbsSound
import MidfallSecurity.Opening.Pairing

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
open Midfall.Security Abstract Polynomial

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

/-! ## `diff_root` and `bad_count` for `refProtocol` -/

/-- **The `diff_root` law of `ChainProtocol.Laws` for `refProtocol`.** -/
theorem refProtocol_diff_root (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N D : ℕ)
    (L : Layers p G₁ G₂ Gₜ)
    (accepts : Array (Fr p) → List (RefBundle p G₁) → List (Fr p) → Prop)
    (hN : 0 < N) (hND : N ≤ D + 1) :
    ∀ (τ : Fr p) (m : RefBundle p G₁) (e e' : RefCoeffs p),
      (refProtocol E F vk C N L accepts).valid τ m e →
      (refProtocol E F vk C N L accepts).valid τ m e' → e ≠ e' →
      (refProtocol E F vk C N L accepts).diff m e e' ≠ 0 ∧
        ((refProtocol E F vk C N L accepts).diff m e e').eval τ = 0 ∧
        ((refProtocol E F vk C N L accepts).diff m e e').natDegree ≤ D := by
  intro τ m e e' h1 h2 hne
  refine ⟨coeffDiff_ne_zero h1 h2 hne, coeffDiff_eval_eq_zero h1 h2, ?_⟩
  have hdeg := coeffDiff_natDegree_lt h1 h2 hN
  change (coeffDiff e e').natDegree ≤ D
  omega

/-- **The `bad_count` law for `refProtocol` at the concrete pending record `badPending`.** -/
theorem refProtocol_bad_count_badPending
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ)
    (accepts : Array (Fr p) → List (RefBundle p G₁) → List (Fr p) → Prop) :
    ∀ (j : ℕ) (s : Array (Fr p)) (ms : List (RefBundle p G₁)) (es : List (RefCoeffs p))
      (ch : List (Fr p)),
      AtMost ((refProtocol E F vk C N
          (Layers.ofLayers (badPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
            (P := P))) accepts).bad j s ms es ch)
        (roundDegree (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F N j) := by
  intro j s ms es ch
  simpa only [refProtocol, Layers.ofLayers, badPending] using
    (badSets_small (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk N s j (flatBundles ms) (polyEnv es) ch)

/-- **The `bad_count` law for `refProtocol` at the concrete pending record `soundPending`.** -/
theorem refProtocol_bad_count_soundPending
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ)
    (accepts : Array (Fr p) → List (RefBundle p G₁) → List (Fr p) → Prop) :
    ∀ (j : ℕ) (s : Array (Fr p)) (ms : List (RefBundle p G₁)) (es : List (RefCoeffs p))
      (ch : List (Fr p)),
      AtMost ((refProtocol E F vk C N
          (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
            (P := P) base)) accepts).bad j s ms es ch)
        (roundDegree (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F N j) := by
  intro j s ms es ch
  simpa only [refProtocol, Layers.ofLayers, soundPending] using
    (badSets_small (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk N s j (flatBundles ms) (polyEnv es) ch)

end Midfall.Security.Assembly
