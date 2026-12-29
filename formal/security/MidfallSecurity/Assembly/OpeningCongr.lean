import MidfallSecurity.Assembly.AbsSound
import MidfallSecurity.Assembly.OpeningDeg

/-!
# Congruence of the opening grouping in its challenge prefix

`openingGrouped` reads the challenge prefix only through the user challenges, `θ, β, γ, trash`,
`y` and `x`; the opening challenges `x1 … x4` are not read.  Hence it is unchanged when the
prefix is truncated after `x` (`openingGrouped_take_eq`).  This identifies the opening grouping of
a round bad set (whose prefix is `(challengeList vk ch).take j`) with the grouping of the full
challenge list, so the opening bad sets of `opening_abs` transfer to the concrete `badSet`.
-/

set_option autoImplicit false

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Abstract Midfall.Security.Opening
open Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

private theorem identitiesOf_congr (δ : Fr p) (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (inst : Array (Fr p)) (evals : List (Fr p)) {ch1 ch2 : Challenges (Fr p)}
    (huser : ch1.user = ch2.user) (hθ : ch1.θ = ch2.θ) (hβ : ch1.β = ch2.β)
    (hγ : ch1.γ = ch2.γ) (htr : ch1.trash = ch2.trash) (hx : ch1.x = ch2.x) :
    Formulas.identitiesOf δ vk F inst ch1 evals = Formulas.identitiesOf δ vk F inst ch2 evals := by
  unfold Formulas.identitiesOf
  simp only [huser, hθ, hβ, hγ, htr, hx]

private theorem linPolyOf_congr (C : Circuit (Fr p)) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    {ch1 ch2 : Challenges (Fr p)} (polys : ℕ → Polynomial (Fr p)) (ids : List (Option ℕ × Fr p))
    (hx : ch1.x = ch2.x) (hy : ch1.y = ch2.y) :
    linPolyOf C F vk ch1 polys ids = linPolyOf C F vk ch2 polys ids := by
  unfold linPolyOf
  simp only [hx, hy]

private theorem linComOf_congr (vk : VerifyingKey (Fr p) G₁) {ch1 ch2 : Challenges (Fr p)}
    (pr : Abs.Proof (Fr p) G₁) (ids : List (Option ℕ × Fr p))
    (hx : ch1.x = ch2.x) (hy : ch1.y = ch2.y) :
    linComOf vk ch1 pr ids = linComOf vk ch2 pr ids := by
  unfold linComOf
  simp only [hx, hy]

private theorem linEvalOf_congr {ch1 ch2 : Challenges (Fr p)} (ids : List (Option ℕ × Fr p))
    (hy : ch1.y = ch2.y) :
    linEvalOf ch1 ids = linEvalOf ch2 ids := by
  unfold linEvalOf
  simp only [hy]

private theorem queryPoly_congr (C : Circuit (Fr p)) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    {ch1 ch2 : Challenges (Fr p)} (polys : ℕ → Polynomial (Fr p)) (ids : List (Option ℕ × Fr p))
    (k : ℕ) (hx : ch1.x = ch2.x) (hy : ch1.y = ch2.y) :
    queryPoly C F vk ch1 polys ids k = queryPoly C F vk ch2 polys ids k := by
  unfold queryPoly
  split
  · rfl
  · exact linPolyOf_congr C F vk polys ids hx hy

/-- **The opening grouping depends only on the challenge fields up to `x`.** Two prefixes whose
    `chOfPrefix` agree on `user`, `θ, β, γ, trash`, `y` and `x` give the same grouping. -/
theorem openingGrouped_congr (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (polys : ℕ → Polynomial (Fr p)) {l1 l2 : List (Fr p)}
    (huser : (chOfPrefix C.cs l1).user = (chOfPrefix C.cs l2).user)
    (hθ : (chOfPrefix C.cs l1).θ = (chOfPrefix C.cs l2).θ)
    (hβ : (chOfPrefix C.cs l1).β = (chOfPrefix C.cs l2).β)
    (hγ : (chOfPrefix C.cs l1).γ = (chOfPrefix C.cs l2).γ)
    (htr : (chOfPrefix C.cs l1).trash = (chOfPrefix C.cs l2).trash)
    (hy : (chOfPrefix C.cs l1).y = (chOfPrefix C.cs l2).y)
    (hx : (chOfPrefix C.cs l1).x = (chOfPrefix C.cs l2).x) :
    openingGrouped E C F vk inst ms polys l1 =
      openingGrouped E C F vk inst ms polys l2 := by
  unfold openingGrouped
  simp only [identitiesOf_congr E.delta vk F inst _ huser hθ hβ hγ htr hx,
    linComOf_congr vk _ _ hx hy, linEvalOf_congr _ hy, hx]
  cases Formulas.identitiesOf E.delta vk F inst (chOfPrefix C.cs l2)
    (Abs.parse vk F ms).evals with
  | none => rfl
  | some ids =>
    simp only [queryPoly_congr C F vk polys ids _ hx hy]

private theorem getD_take_of_lt {α : Type} {l : List α} {j i : ℕ} {d : α} (h : i < j) :
    (l.take j).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]

/-- **Truncating the challenge prefix after `x` does not change the opening grouping.** The
    prefix must keep at least the six named challenges `θ … x` (the user challenges come first).
    -/
theorem openingGrouped_take_eq (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (polys : ℕ → Polynomial (Fr p)) (l : List (Fr p)) (j : ℕ)
    (hj : uLenOf C.cs + 6 ≤ j) :
    openingGrouped E C F vk inst ms polys (l.take j) =
      openingGrouped E C F vk inst ms polys l := by
  apply openingGrouped_congr (l1 := l.take j) (l2 := l)
  · show userArrOf C.cs (l.take j) = userArrOf C.cs l
    unfold userArrOf
    congr 1
    rw [List.take_take]
    have hmin : min (uLenOf C.cs) j = uLenOf C.cs := by omega
    rw [hmin]
  · exact getD_take_of_lt (by omega : uLenOf C.cs < j)
  · exact getD_take_of_lt (by omega : uLenOf C.cs + 1 < j)
  · exact getD_take_of_lt (by omega : uLenOf C.cs + 2 < j)
  · exact getD_take_of_lt (by omega : uLenOf C.cs + 3 < j)
  · exact getD_take_of_lt (by omega : uLenOf C.cs + 4 < j)
  · exact getD_take_of_lt (by omega : uLenOf C.cs + 5 < j)

/-- **The `x1` bad set is unchanged by truncating the prefix after `x`.** -/
theorem x1Bad_take_eq (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (l : List (Fr p)) (j : ℕ)
    (hK : KeyOf (P := P) C F τ N vk) (hj : uLenOf C.cs + 6 ≤ j) :
    x1Bad (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk inst ms polys
        (l.take j) =
      x1Bad (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk inst ms polys l := by
  have hg1 := openingGuard1_openingGrouped E C F vk τ N inst ms polys (l.take j) hK
  have hg2 := openingGuard1_openingGrouped E C F vk τ N inst ms polys l hK
  have hΓ := openingGrouped_take_eq E C F vk inst ms polys l j hj
  unfold x1Bad
  dsimp only
  rw [dif_pos hg1, dif_pos hg2, hΓ]

/-- **The `x2` bad set is unchanged by truncating the prefix after `x1`.** -/
theorem x2Bad_take_eq (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (l : List (Fr p)) (j : ℕ)
    (hK : KeyOf (P := P) C F τ N vk) (hj : uLenOf C.cs + 7 ≤ j) :
    x2Bad (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk inst ms polys
        (l.take j) =
      x2Bad (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk inst ms polys l := by
  have hg1 := openingGrouped_m_le_qBound E C F vk τ N inst ms polys (l.take j) hK
  have hg2 := openingGrouped_m_le_qBound E C F vk τ N inst ms polys l hK
  have hΓ := openingGrouped_take_eq E C F vk inst ms polys l j (by omega)
  have hx1 : (chOfPrefix C.cs (l.take j)).x1 = (chOfPrefix C.cs l).x1 := by
    show (l.take j).getD (uLenOf C.cs + 6) 0 = l.getD (uLenOf C.cs + 6) 0
    exact getD_take_of_lt (by omega)
  unfold x2Bad
  dsimp only
  rw [dif_pos hg1, dif_pos hg2, hΓ, hx1]

/-- **The `x4` bad set is unchanged by truncating the prefix after `x3`.** -/
theorem x4Bad_take_eq (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (l : List (Fr p)) (j : ℕ)
    (hK : KeyOf (P := P) C F τ N vk) (hj : uLenOf C.cs + 9 ≤ j) :
    x4Bad (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk inst ms polys
        (l.take j) =
      x4Bad (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk inst ms polys l := by
  have hg1 := openingGrouped_m_le_qBound E C F vk τ N inst ms polys (l.take j) hK
  have hg2 := openingGrouped_m_le_qBound E C F vk τ N inst ms polys l hK
  have hΓ := openingGrouped_take_eq E C F vk inst ms polys l j (by omega)
  have hx1 : (chOfPrefix C.cs (l.take j)).x1 = (chOfPrefix C.cs l).x1 := by
    show (l.take j).getD (uLenOf C.cs + 6) 0 = l.getD (uLenOf C.cs + 6) 0
    exact getD_take_of_lt (by omega)
  have hx2 : (chOfPrefix C.cs (l.take j)).x2 = (chOfPrefix C.cs l).x2 := by
    show (l.take j).getD (uLenOf C.cs + 7) 0 = l.getD (uLenOf C.cs + 7) 0
    exact getD_take_of_lt (by omega)
  have hx3 : (chOfPrefix C.cs (l.take j)).x3 = (chOfPrefix C.cs l).x3 := by
    show (l.take j).getD (uLenOf C.cs + 8) 0 = l.getD (uLenOf C.cs + 8) 0
    exact getD_take_of_lt (by omega)
  unfold x4Bad
  dsimp only
  rw [dif_pos hg1, dif_pos hg2, hΓ, hx1, hx2, hx3]

/-- **The `x3` bad set is unchanged by truncating the prefix after `x2`**, provided the degree
    bound `hdeg` holds (the `x3Bad` guard). -/
theorem x3Bad_take_eq (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (l : List (Fr p)) (j : ℕ)
    (hK : KeyOf (P := P) C F τ N vk) (hdeg : ∀ i, (polys i).natDegree < N)
    (hj : uLenOf C.cs + 8 ≤ j) :
    x3Bad (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst ms polys
        (l.take j) =
      x3Bad (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst ms polys l := by
  have hg1 := openingGrouped_x3Guard E C F vk τ N inst ms polys (l.take j) hK hdeg
  have hg2 := openingGrouped_x3Guard E C F vk τ N inst ms polys l hK hdeg
  have hΓ := openingGrouped_take_eq E C F vk inst ms polys l j (by omega)
  have hx1 : (chOfPrefix C.cs (l.take j)).x1 = (chOfPrefix C.cs l).x1 := by
    show (l.take j).getD (uLenOf C.cs + 6) 0 = l.getD (uLenOf C.cs + 6) 0
    exact getD_take_of_lt (by omega)
  have hx2 : (chOfPrefix C.cs (l.take j)).x2 = (chOfPrefix C.cs l).x2 := by
    show (l.take j).getD (uLenOf C.cs + 7) 0 = l.getD (uLenOf C.cs + 7) 0
    exact getD_take_of_lt (by omega)
  unfold x3Bad
  dsimp only
  rw [dif_pos hg1, dif_pos hg2, hΓ, hx1, hx2]

end Midfall.Security.Assembly
