import MidfallSecurity.Assembly.AbsConverseFull

set_option autoImplicit false

noncomputable section

namespace Midfall.Security.Completeness

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security.Abstract Midfall.Security.Assembly
open Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

variable {C : Circuit (Fr p)} {N : ℕ}

/-- The parsed honest proof has exactly the honest polynomials and scalars. -/
theorem parse_honestMsgs (F : Features) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p)
    (h : Honest C N)
    (hcom : (comPolys C h).length = (commitReads vk F).length)
    (hev : h.evals.length = (evalReads vk F).length)
    (hq : h.qEvals.length = pointSetCount vk F) :
    Abs.parse vk F (honestMsgs (P := P) h τ) =
      { coms := (comPolys C h).map (fun f => commit (P := P) τ f)
        limbs := ((comPolys C h).drop ((comPolys C h).length - quotientLimbs vk F)).map
          (fun f => commit (P := P) τ f)
        evals := h.evals
        fCom := commit (P := P) τ h.fPoly
        qEvals := h.qEvals
        pi := commit (P := P) τ h.piPoly } := by
  have hdrop (n : ℕ) :
      List.drop ((comPolys C h).length + n)
        ((comPolys C h).map (fun f => (Msg.g1 (commit (P := P) τ f) : Msg (Fr p) G₁))) =
        ([] : List (Msg (Fr p) G₁)) :=
    List.drop_eq_nil_of_le (by simp)
  have hpi : List.drop (1 + h.qEvals.length)
      (Msg.g1 (commit (P := P) τ h.fPoly) ::
        (h.qEvals.map Msg.fr ++ [Msg.g1 (commit (P := P) τ h.piPoly)])) =
      [Msg.g1 (commit (P := P) τ h.piPoly)] := by
    rw [show 1 + h.qEvals.length = h.qEvals.length + 1 by omega, List.drop_succ_cons]
    exact List.drop_left' (by simp)
  unfold Abs.parse honestMsgs
  dsimp only
  simp only [← hcom, ← hev, ← hq]
  simp [Abstract.points, Abstract.scalarsOf, List.take_append, List.drop_append,
    List.filterMap_append, hdrop, hpi]

/-- The parsed honest proof, with the read-length hypotheses discharged from `honest_lengths`. -/
theorem parse_honestMsgs_of (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst) :
    Abs.parse vk F (honestMsgs (P := P) h τ) =
      { coms := (comPolys C h).map (fun f => commit (P := P) τ f)
        limbs := ((comPolys C h).drop ((comPolys C h).length - quotientLimbs vk F)).map
          (fun f => commit (P := P) τ f)
        evals := h.evals
        fCom := commit (P := P) τ h.fPoly
        qEvals := h.qEvals
        pi := commit (P := P) τ h.piPoly } := by
  obtain ⟨hcom, hev, hq⟩ := honest_lengths E F τ vk inst h ch hk hI hN
  exact parse_honestMsgs F vk τ h hcom hev hq

/-- The honest parsed evaluations have identity values: from the quotient identity at `x`,
    with `DeltaOf E C` and the parsed honest proof. -/
theorem identitiesOf_honest (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst) (hD : DeltaOf E C) :
    ∃ ids : List (Option Nat × Fr p),
      Formulas.identitiesOf E.delta vk F inst ch
        (Abs.parse vk F (honestMsgs (P := P) h τ)).evals = some ids := by
  obtain ⟨ids, hids, -⟩ := hI.quotient ch.x hN.xOff
  refine ⟨ids, ?_⟩
  have hparse := parse_honestMsgs_of E H F vk τ inst h ch hk hI hN
  have hev : (Abs.parse vk F (honestMsgs (P := P) h τ)).evals = h.evals := by
    rw [hparse]
  rw [hev, hI.evals]
  have hch : ({ ch with x := ch.x } : Challenges (Fr p)) = ch := by
    cases ch; rfl
  change Formulas.identitiesOf C.δ vk F inst ch (evalsAt F vk C h ch.x) = some ids at hids
  rw [hD]
  simpa [idsAt, hch] using hids

end Midfall.Security.Completeness
