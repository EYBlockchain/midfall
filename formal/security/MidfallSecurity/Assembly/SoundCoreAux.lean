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

/-- **A simple selector's column index is a fixed commitment index.** From `KeyOf.selectors` and
    the selector-count agreement in `KeyShape.trace.selectors`: the simple flags are exactly one
    per simple-selector column in `range numFixedColumns`, so a gate's `firstSimple` index is
    below `numFixedColumns`, hence below `vk.fixedCommitments.size` by `KeyOf.fixed`. -/
theorem firstSimple_index_lt_fixedCommitments
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) :
    ∀ g ∈ C.cs.gates.toList, ∀ P ∈ g.polys.toList, ∀ s,
      Midfall.Spec.firstSimple g = some s → s.index < vk.fixedCommitments.size := by
  intro g hg P hP s hs
  have hsel := (hK.selectors).1 g (by simpa using hg) P (by simpa using hP)
  rw [hs] at hsel
  have hhas : C.cs.hasSimpleSelectorCol s.index = true := hsel.2
  let flags : List SelectorFlag := C.cs.selectorFlags.toList
  let sflags : List SelectorFlag := flags.filter (fun f => f.isSimple)
  let cols : List ℕ := (List.range C.cs.numFixedColumns).filter C.cs.hasSimpleSelectorCol
  have hnum : C.cs.numSimpleSelectors = sflags.length := by
    unfold ConstraintSystem.numSimpleSelectors
    have hto : sflags = (C.cs.selectorFlags.filter (fun f => f.isSimple)).toList := by
      simp [sflags, flags]
    rw [hto, Array.length_toList]
  have hcount : C.cs.numSimpleSelectors = cols.length := by
    have hselc := hK.shape.trace.selectors
    rw [hK.cs] at hselc
    simpa [cols, Midfall.Gen.Quotient.selectorCols] using hselc
  let S : Finset ℕ := (sflags.filterMap fun f => f.colIdx).toFinset
  have hmem_has : ∀ c, c ∈ S ↔ C.cs.hasSimpleSelectorCol c = true := by
    intro c
    unfold S
    rw [List.mem_toFinset, List.mem_filterMap]
    constructor
    · rintro ⟨f, hf, hfc⟩
      rw [List.mem_filter] at hf
      obtain ⟨hfm, hfs⟩ := hf
      unfold ConstraintSystem.hasSimpleSelectorCol
      rw [List.any_eq_true]
      exact ⟨f, hfm, by simp [hfs, hfc]⟩
    · intro hc
      unfold ConstraintSystem.hasSimpleSelectorCol at hc
      rw [List.any_eq_true] at hc
      obtain ⟨f, hf, hbf⟩ := hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hbf
      exact ⟨f, List.mem_filter.mpr ⟨hf, hbf.1⟩, hbf.2⟩
  have hcols_eq : cols.toFinset = S.filter (fun c => c < C.cs.numFixedColumns) := by
    ext c
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, cols, Finset.mem_filter]
    rw [hmem_has c]
    constructor
    · rintro ⟨hc, hlt⟩; exact ⟨hlt, hc⟩
    · rintro ⟨hlt, hc⟩; exact ⟨hc, hlt⟩
  have hcols_len : cols.length = (S.filter (fun c => c < C.cs.numFixedColumns)).card := by
    rw [← hcols_eq]
    have hnd : cols.Nodup := (List.nodup_range).filter _
    exact (List.toFinset_card_of_nodup hnd).symm
  have hS_card_le : S.card ≤ sflags.length := by
    calc S.card ≤ (sflags.filterMap fun f => f.colIdx).length :=
          List.toFinset_card_le (sflags.filterMap fun f => f.colIdx)
      _ ≤ sflags.length := List.length_filterMap_le _ _
  have hfilt_le : (S.filter (fun c => c < C.cs.numFixedColumns)).card ≤ S.card :=
    Finset.card_filter_le _ _
  have hS_eq_card : (S.filter (fun c => c < C.cs.numFixedColumns)).card = S.card := by
    have h1 : S.card ≤ (S.filter (fun c => c < C.cs.numFixedColumns)).card := by omega
    exact (Finset.card_le_card (Finset.filter_subset _ _)).antisymm h1
  have hfilt_eq : S.filter (fun c => c < C.cs.numFixedColumns) = S :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hS_eq_card.symm)
  have hs_in_S : s.index ∈ S := by
    rw [hmem_has s.index]
    exact hhas
  have hs_lt_cols : s.index < C.cs.numFixedColumns := by
    rw [← hfilt_eq] at hs_in_S
    exact (Finset.mem_filter.mp hs_in_S).2
  have hfix := hK.fixed s.index hs_lt_cols
  exact (Array.getElem?_eq_some_iff.mp hfix).1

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
