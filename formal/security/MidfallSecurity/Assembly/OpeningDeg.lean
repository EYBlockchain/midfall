import MidfallSecurity.Assembly.AbsSound
import MidfallSecurity.Assembly.Explained

/-!
# Assembly.OpeningDeg: degree bounds for the `x3` opening guard

This file proves the polynomial degree bounds needed to discharge the guard of `x3Bad`
in `Assembly.Bad`, namely `1 ≤ N`, the degree of every polynomial of the opening grouping,
the degree of the `f_com` polynomial, and the point-set cardinal bound.
-/

set_option autoImplicit false

noncomputable section

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Abstract Midfall.Security.Opening Midfall.Security.Vanishing
open Midfall.Security.Permutation Midfall.Security.Logup
open Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

attribute [local instance] Classical.propDecidable

/-- **Degree of the linearisation polynomial.** -/
theorem linPolyOf_natDegree_lt (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) {τ : Fr p} {N : ℕ}
    (hK : KeyOf (P := P) C F τ N vk) (ch : Challenges (Fr p))
    (polys : ℕ → Polynomial (Fr p)) (ids : List (Option ℕ × Fr p))
    (hN : 0 < N) (hdeg : ∀ i, (polys i).natDegree < N) :
    (linPolyOf C F vk ch polys ids).natDegree < N := by
  unfold linPolyOf
  refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
  · refine natDegree_list_sum_lt hN _ fun f hf => ?_
    rw [List.mem_map] at hf
    obtain ⟨i, -, rfl⟩ := hf
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (hdeg _)
  · refine natDegree_list_sum_lt hN _ fun f hf => ?_
    rw [List.mem_map] at hf
    obtain ⟨c, -, rfl⟩ := hf
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _)
      (natDegree_fixedPoly_lt (P := P) hK c)

/-- **Degree of the polynomial at a commitment slot.** -/
theorem polyAtSlot_natDegree_lt (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) {τ : Fr p} {N : ℕ}
    (hK : KeyOf (P := P) C F τ N vk) (polys : ℕ → Polynomial (Fr p))
    (hN : 0 < N) (hdeg : ∀ i, (polys i).natDegree < N) (slot : CommitSlot) :
    (polyAtSlot C vk polys slot).natDegree < N := by
  cases slot with
  | advice proof col =>
      simp only [polyAtSlot]
      split_ifs with hp
      · unfold advicePolyOf
        cases h : advicePos vk.cs col with
        | none => simpa using hN
        | some i => simpa using hdeg i
      · simpa using hN
  | instance_ proof col =>
      simp [polyAtSlot, hN]
  | permProduct proof i =>
      simp only [polyAtSlot]
      split_ifs with hp
      · exact hdeg _
      · simpa using hN
  | lookupM proof l =>
      simp only [polyAtSlot]
      split_ifs with hp
      · exact hdeg _
      · simpa using hN
  | lookupHelper proof l j =>
      simp only [polyAtSlot]
      split_ifs with hp
      · exact hdeg _
      · simpa using hN
  | lookupAcc proof l =>
      simp only [polyAtSlot]
      split_ifs with hp
      · exact hdeg _
      · simpa using hN
  | trash proof i =>
      simp only [polyAtSlot]
      split_ifs with hp
      · exact hdeg _
      · simpa using hN
  | fixed col =>
      simpa only [polyAtSlot] using natDegree_fixedPoly_lt (P := P) hK col
  | sigma i =>
      simpa only [polyAtSlot] using natDegree_sigmaPoly_lt (P := P) hK i
  | anon i =>
      simp [polyAtSlot, hN]

/-- **Degree of a query polynomial.** -/
theorem queryPoly_natDegree_lt (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) {τ : Fr p} {N : ℕ}
    (hK : KeyOf (P := P) C F τ N vk) (ch : Challenges (Fr p))
    (polys : ℕ → Polynomial (Fr p)) (ids : List (Option ℕ × Fr p))
    (hN : 0 < N) (hdeg : ∀ i, (polys i).natDegree < N) (k : ℕ) :
    (queryPoly C F vk ch polys ids k).natDegree < N := by
  unfold queryPoly
  cases h : (queryShape vk F).getD k (none, Rotation.cur) with
  | mk slotOpt rot =>
      cases slotOpt with
      | none => exact linPolyOf_natDegree_lt C F vk hK ch polys ids hN hdeg
      | some slot =>
          exact polyAtSlot_natDegree_lt C F vk hK polys hN hdeg slot

/-- **Degree of every polynomial of a grouping built from sets and query polynomials.** -/
theorem groupedOfSets_poly_natDegree_lt
    (sets : List (List (Fr p) × List (G₁ × List (Fr p))))
    (claims : List (Fr p × G₁ × Fr p)) (qpoly : ℕ → Polynomial (Fr p))
    {N : ℕ} (hN : 0 < N) (hq : ∀ k, (qpoly k).natDegree < N) :
    ∀ i j, ((groupedOfSets sets claims qpoly).poly i j).natDegree < N := by
  classical
  intro i j
  unfold groupedOfSets
  dsimp only
  split
  · exact hq _
  · simpa using hN

/-- The coefficient polynomial behind any single message has degree below `N`. -/
private theorem repOf_getD_poly_deg {τ : Fr p} {N : ℕ} {m : Msg (Fr p) G₁}
    (r : RepOf (P := P) τ N m) (hN : 0 < N) :
    ((RepOf.poly? (P := P) m r).getD 0).natDegree < N := by
  cases m with
  | g1 Q =>
      simpa only [RepOf.poly?, Option.getD_some] using r.deg
  | fr s =>
      simpa [RepOf.poly?] using hN

/-- **Degree of a coefficient polynomial of a proof message.** -/
theorem repsPoly_natDegree_lt {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    {ms : List (Msg (Fr p) G₁)} (ρ : Reps (P := P) τ N ms) (i : ℕ) :
    (ρ.poly i).natDegree < N := by
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  unfold Reps.poly
  by_cases hi : i < ms.length
  · rw [dif_pos hi]
    exact repOf_getD_poly_deg (P := P) (ρ ⟨i, hi⟩) hN
  · rw [dif_neg hi]
    simpa using hN

/-- The empty grouping has no point sets. -/
private theorem emptyGrouped_allPts_card (C : Circuit (Fr p)) :
    (emptyGrouped p).allPts.card ≤ qBound C := by
  have h : (emptyGrouped p).allPts = ∅ := by
    ext z
    simp only [Grouped.allPts, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    rintro ⟨i, _⟩
    exact i.elim0
  rw [h]
  simp

/-- **The `x3` opening guard** of `openingGrouped`: the setup is nonempty, every grouping
polynomial and the `f_com` polynomial have degree below `N`, and the union of the point sets has
at most `qBound C` points. -/
theorem openingGrouped_x3Guard
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p))
    (chPrefix : List (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hdeg : ∀ i, (polys i).natDegree < N) :
    1 ≤ N ∧
      (∀ i j, ((openingGrouped E C F vk inst ms polys chPrefix).poly i j).natDegree < N) ∧
      (polys (idxFCom vk F)).natDegree < N ∧
      (openingGrouped E C F vk inst ms polys chPrefix).allPts.card ≤ qBound C := by
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  refine ⟨by omega, ?_, hdeg (idxFCom vk F), ?_⟩
  · unfold openingGrouped
    dsimp only
    cases hIds : Formulas.identitiesOf E.delta vk F inst (chOfPrefix C.cs chPrefix)
        (Abstract.Abs.parse vk F ms).evals with
    | none =>
        intro i j
        exact i.elim0
    | some ids =>
        dsimp only
        cases hClaims : Formulas.claimsOf vk F (chOfPrefix C.cs chPrefix).x
            (Abstract.Abs.parse vk F ms)
            (linComOf vk (chOfPrefix C.cs chPrefix) (Abstract.Abs.parse vk F ms) ids)
            (linEvalOf (chOfPrefix C.cs chPrefix) ids) with
        | none =>
            intro i j
            exact i.elim0
        | some claims =>
            dsimp only
            cases hSets : Formulas.setsOf ((queryShape vk F).map (·.1)) claims with
            | none =>
                intro i j
                exact i.elim0
            | some sets =>
                dsimp only
                intro i j
                exact groupedOfSets_poly_natDegree_lt sets claims
                  (fun k => queryPoly C F vk (chOfPrefix C.cs chPrefix) polys ids k) hN
                  (fun k => queryPoly_natDegree_lt C F vk hK (chOfPrefix C.cs chPrefix) polys ids
                    hN hdeg k) i j
  · unfold openingGrouped
    dsimp only
    cases hIds : Formulas.identitiesOf E.delta vk F inst (chOfPrefix C.cs chPrefix)
        (Abstract.Abs.parse vk F ms).evals with
    | none => exact emptyGrouped_allPts_card C
    | some ids =>
        dsimp only
        cases hClaims : Formulas.claimsOf vk F (chOfPrefix C.cs chPrefix).x
            (Abstract.Abs.parse vk F ms)
            (linComOf vk (chOfPrefix C.cs chPrefix) (Abstract.Abs.parse vk F ms) ids)
            (linEvalOf (chOfPrefix C.cs chPrefix) ids) with
        | none => exact emptyGrouped_allPts_card C
        | some claims =>
            dsimp only
            cases hSets : Formulas.setsOf ((queryShape vk F).map (·.1)) claims with
            | none => exact emptyGrouped_allPts_card C
            | some sets =>
                dsimp only
                have hpts := groupedOfSets_allPts_card_le sets claims
                  ((queryShape vk F).map (·.1))
                  (fun k => queryPoly C F vk (chOfPrefix C.cs chPrefix) polys ids k) hSets
                have hlen : (queryShape vk F).length = claims.length :=
                  (claimsOf_facts hClaims).1
                have hq := queryShape_length_le_qBound (P := P) hK
                omega

end Midfall.Security.Assembly
