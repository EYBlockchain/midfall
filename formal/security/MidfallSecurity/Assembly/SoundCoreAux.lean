import MidfallSecurity.Assembly.LayerOutcome
import MidfallSecurity.Assembly.LookupBridge
import MidfallSecurity.Assembly.OpeningExplain

/-!
# Assembly.SoundCoreAux: small T3 ingredients

Helpers for the T3 assembly: the quotient-limb equality from `KeyOf`, the `x ^ n ≠ 1` fact from
exclusion from `badX`, and the early-round outcome wrappers combining `LayerOutcome` with the
chunked lookup bridge.
-/

set_option autoImplicit false

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Abstract Midfall.Security.Opening Midfall.Security.Vanishing
open Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- The quotient limb count of a circuit is the key's, from `KeyOf`. -/
theorem quotientLimbsC_eq_of_keyOf {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) :
    quotientLimbsC C F = quotientLimbs vk F := by
  unfold quotientLimbsC circDeg quotientLimbs
  rw [← hK.cs, hK.degree]
  have hc := hK.shape.trace.counts.2.2
  unfold quotientLimbs at hc
  by_cases h : F.outerSingleHCommitment
  · simp [h]
  · simp only [h, if_false] at hc ⊢
    rw [hc]

/-- Exclusion from `badX` gives `x ^ n ≠ 1`. -/
theorem x_pow_ne_one_of_not_badX (env : PolyEnv (Fr p)) (n : ℕ) {ℓ : ℕ}
    {N : Polynomial (Fr p)} {h : Fin ℓ → Polynomial (Fr p)} {x : Fr p}
    (hx : x ∉ badX env.ω n N h) : x ^ n ≠ 1 :=
  fun hpow => hx (Or.inl hpow)

/-- Membership in `permBetaBad` gives `Outcome` (bad challenge). -/
theorem outcome_of_mem_permBetaBad
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (H : Hash) (ch : Challenges (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hch : ch = Abs.challenges H E F vk inst ms)
    (hbad : ch.β ∈ permBetaBad (extractEnv (P := P) C τ N ms ρ ch.user inst) C) :
    Outcome (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) base)) E C F vk τ N inst ms ρ ch :=
  outcome_of_badChallenge _ E C F vk τ N inst ms ρ ch
    (badChallenge_of_mem_betaBad base E C F vk τ N inst ms ρ H ch hK hch (Or.inl hbad))

/-- Membership in `permGammaBad` gives `Outcome` (bad challenge). -/
theorem outcome_of_mem_permGammaBad
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (H : Hash) (ch : Challenges (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hch : ch = Abs.challenges H E F vk inst ms)
    (hbad : ch.γ ∈ permGammaBad (extractEnv (P := P) C τ N ms ρ ch.user inst) C ch.β) :
    Outcome (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) base)) E C F vk τ N inst ms ρ ch :=
  outcome_of_badChallenge _ E C F vk τ N inst ms ρ ch
    (badChallenge_of_mem_gammaBad base E C F vk τ N inst ms ρ H ch hK hch hbad)

/-- Membership in a chunked LogUp `beta` bad set gives `Outcome` (bad challenge), through
    `badBeta_chunked_subset_logupBetaBad_extractEnv`. -/
theorem outcome_of_mem_chunked_badBeta
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (H : Hash) (ch : Challenges (Fr p))
    (cl : (l : Fin C.cs.lookups.size) → LogupChunkedArgument (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hch : ch = Abs.challenges H E F vk inst ms)
    (hcl : ∀ l : Fin C.cs.lookups.size,
      (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok (cl l))
    (hbad : ch.β ∈ ⋃ l : Fin C.cs.lookups.size,
      Midfall.Security.Logup.badBeta C.usable C.n
        (Midfall.Security.Logup.LookupChunks.chunkOf (cl l))
        (Midfall.Security.Logup.lookupRows C ch.user inst (extract (P := P) C τ N ms ρ) (cl l))
        ch.θ (fun i => (ρ.poly (idxLookupMC C l.1)).eval (C.ω ^ i))) :
    Outcome (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) base)) E C F vk τ N inst ms ρ ch :=
  outcome_of_badChallenge _ E C F vk τ N inst ms ρ ch
    (badChallenge_of_mem_betaBad base E C F vk τ N inst ms ρ H ch hK hch
      (Or.inr (badBeta_chunked_subset_logupBetaBad_extractEnv C ch inst ms ρ cl hK hcl ch.θ ch.β hbad)))

/-- Membership in `thetaBad` gives `Outcome` (bad challenge). -/
theorem outcome_of_mem_thetaBad
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (H : Hash) (ch : Challenges (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hch : ch = Abs.challenges H E F vk inst ms)
    (hbad : ch.θ ∈ thetaBad (extractEnv (P := P) C τ N ms ρ ch.user inst) C) :
    Outcome (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) base)) E C F vk τ N inst ms ρ ch :=
  outcome_of_badChallenge _ E C F vk τ N inst ms ρ ch
    (badChallenge_of_mem_thetaBad base E C F vk τ N inst ms ρ H ch hK hch hbad)

/-- Membership in `badTrashAll` gives `Outcome` (bad challenge). -/
theorem outcome_of_mem_badTrashAll
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (H : Hash) (ch : Challenges (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hch : ch = Abs.challenges H E F vk inst ms)
    (hbad : ch.trash ∈ badTrashAll (extractEnv (P := P) C τ N ms ρ ch.user inst)
      C.cs C.n) :
    Outcome (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) base)) E C F vk τ N inst ms ρ ch :=
  outcome_of_badChallenge _ E C F vk τ N inst ms ρ ch
    (badChallenge_of_mem_badTrashAll base E C F vk τ N inst ms ρ H ch hK hch hbad)

/-- Membership in unguarded `badY` gives `Outcome` (bad challenge), with the `yBad` length
    guard on the extracted environment. -/
theorem outcome_of_mem_badY
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (H : Hash) (ch : Challenges (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hch : ch = Abs.challenges H E F vk inst ms)
    (hguard : (flatIdentities (extractEnv (P := P) C τ N ms ρ ch.user inst)
      C ρ.poly ch).length ≤ idBound C)
    (hbad : ch.y ∈ badY (extractEnv (P := P) C τ N ms ρ ch.user inst).ω C.n
      (flatIdentities (extractEnv (P := P) C τ N ms ρ ch.user inst) C ρ.poly ch)) :
    Outcome (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) base)) E C F vk τ N inst ms ρ ch :=
  outcome_of_badChallenge _ E C F vk τ N inst ms ρ ch
    (badChallenge_of_mem_badY base E C F vk τ N inst ms ρ H ch hK hch hguard hbad)

/-- Membership in unguarded `badX` gives `Outcome` (bad challenge), with the `xBad` guard on
    the extracted environment. -/
theorem outcome_of_mem_badX
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (H : Hash) (ch : Challenges (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hch : ch = Abs.challenges H E F vk inst ms)
    (hguard : IsPrimitiveRoot (extractEnv (P := P) C τ N ms ρ ch.user inst).ω C.n ∧
      ((combine (flatIdentities (extractEnv (P := P) C τ N ms ρ ch.user inst)
          C ρ.poly ch) ch.y - (X ^ C.n - 1) *
        recombine C.n (limbPolys C F ρ.poly))).natDegree ≤ residualBound C F N)
    (hbad : ch.x ∈ badX (extractEnv (P := P) C τ N ms ρ ch.user inst).ω C.n
      (combine (flatIdentities (extractEnv (P := P) C τ N ms ρ ch.user inst)
        C ρ.poly ch) ch.y) (limbPolys C F ρ.poly)) :
    Outcome (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) base)) E C F vk τ N inst ms ρ ch :=
  outcome_of_badChallenge _ E C F vk τ N inst ms ρ ch
    (badChallenge_of_mem_badX base E C F vk τ N inst ms ρ H ch hK hch hguard hbad)

end Midfall.Security.Assembly
