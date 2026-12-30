import MidfallSecurity.Assembly.OpeningOutcome
import MidfallSecurity.Abstract.RefinementZeroSafe
import MidfallSecurity.Assembly.OpeningExplain
import MidfallSecurity.Assembly.OpeningLength
import MidfallSecurity.Assembly.OpeningForms
import MidfallSecurity.Assembly.IdentityDegrees
import MidfallSecurity.Assembly.LookupBridge
import MidfallSecurity.Assembly.ClaimsLin
import MidfallSecurity.Assembly.SoundCoreAux

/-!
# Assembly.SoundCore: conditional T3 assembly

This file assembles the zero-safe refinement S1, the opening layer S3, the layer-B/C/D
adapters and the concrete bad-set record into `Statements.Outcome` for
`Layers.ofLayers (soundPending base)`.

The frozen T3 statement does not carry several facts that the assembly needs from the key, the
circuit degree and the opening commitments (proposals C28-C31): the schedule of the proof
messages, the fixed-commitment array size, the `circDeg` bound of `residualBound`, and lookup
width uniformity.  They are explicit parameters of `soundCore_of_pieces` below; once the owner
decides on the proposals, `Statements.SoundCore` can be obtained by discharging them from
`KeyOf` (or their proposed strengthened versions).  The former C32 side conditions are no longer
needed: equal commitments with unequal assigned polynomials are routed to the existing root
outcome (`outcome_of_claimCollision`), and otherwise `claimPoly_linCom_of_congr` identifies the
linearisation polynomial.
-/

set_option autoImplicit false

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Abstract Midfall.Security.Opening Midfall.Security.Vanishing
open Midfall.Security.Logup
open Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **T3 assembly modulo the missing hypotheses C28-C32.** -/
theorem soundCore_of_pieces
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (τ : Fr p) (N : ℕ) (C : Circuit (Fr p))
    (hE : EnvOk E F) (hD : DeltaOf E C) (hs : SrsOf (P := P) τ params)
    (hK : KeyOf (P := P) C F τ N vk)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (ch : Challenges (Fr p)) (pr : Abs.Proof (Fr p) G₁)
    (hchAbs : ch = Abs.challenges H E F vk inst ms)
    (hpr : pr = Abs.parse vk F ms)
    (hinst : inst.size ≤ C.n) (hni : inst.size < 2 ^ 31)
    (hms : ms.map Msg.slot = schedule vk F)
    (hv : verifyVia (Gₜ := Gₜ) zeroSafePartials E H F params vk inst
      (msgsWire E ms) = .ok ()) :
    Outcome (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) base)) E C F vk τ N inst ms ρ ch := by
  classical
  have hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns := le_of_eq hK.fixedSize
  have hdegX : circDeg C ≤ (maxExprDegC C + 2) * (quotientLimbsC C F + 1) := by
    simpa only [keyCircDeg_eq, keyMaxExprDeg_eq, keyQuotientLimbs_eq] using hK.degreeBound
  have hWidth : ∀ l : Fin C.cs.lookups.size,
      WidthUniform C.usable (C.cs.lookups[l.1]'l.2).tableExpressions.size
        (Midfall.Security.Assembly.lookupRows
          (extractEnv (P := P) C τ N ms ρ ch.user inst)
          (C.cs.lookups[l.1]'l.2)) := by
    intro l
    exact widthUniform_lookupRows C _ hK.lookupWidth l
  -- S1: zero-safe refinement gives an accepted abstract state.
  obtain ⟨V, hA0⟩ :=
    verifyVia_zeroSafe_refines_abs E H F params vk τ hE hK.shape hs inst ms hni hms hv
  have hA : Abs.AcceptsZS E F vk τ ch inst pr V := by
    simpa only [hchAbs, hpr] using hA0
  let chPrefix : List (Fr p) := Midfall.Security.challengeList vk ch
  have hprefix : chPrefix = Midfall.Security.challengeList vk ch := rfl
  have hch : ch = chOfPrefix C.cs chPrefix := by
    dsimp only [chPrefix]
    rw [hchAbs]
    exact (chOfPrefix_challengeList_of_abs H E F vk inst ms hK.cs).symm
  have hqLimbs : quotientLimbsC C F = quotientLimbs vk F :=
    quotientLimbsC_eq_of_keyOf hK
  -- Opening explanations.
  have hExp : ExplainedAbs (P := P) τ N V.queries
      (claimPoly V.queries (fun k => queryPoly C F vk ch ρ.poly V.ids.toList k)) :=
    explainedAbs_opening hK hfixSize hqLimbs hA ρ hms hpr
  have hfc : pr.fCom = commit (P := P) τ (ρ.poly (idxFCom vk F)) :=
    fCom_eq_commit_poly hK ρ hms hpr
  have hpi : pr.pi = commit (P := P) τ (pointPolyOf ms ρ.poly pr.pi) :=
    pi_eq_commit_pointPolyOf hK ρ hms hpr
  have hqlen : pr.qEvals.length = V.sets.length :=
    qEvals_length_eq_sets E vk ch inst ms pr V hA hms hpr hK
  -- The squeezed raw x3.
  let fields : List (Fr p) :=
    (chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest
  let nU : ℕ := (vk.cs.phases.map (phaseChallenges vk.cs)).sum
  let x3raw : Fr p := (fields.drop nU).getD 8 0
  have hx3 : ch.x3 = x3Of F E.field x3raw := by
    rw [hchAbs]
    dsimp only [Abs.challenges, x3Of, x3raw, fields, nU]
  -- Chunked lookups from KeyShape.trace.chunks.
  have hcirc : circDeg C = vk.csDegree := by
    unfold circDeg
    rw [← hK.cs, hK.degree]
  have hchunk : ∀ l : Fin C.cs.lookups.size,
      ∃ c, (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok c := by
    intro l
    let L := C.cs.lookups[l.1]'l.2
    have hmem : L ∈ vk.cs.lookups.toList := by
      rw [hK.cs]
      exact Array.getElem_mem_toList l.2
    obtain ⟨c, hc⟩ := hK.shape.trace.chunks L hmem
    refine ⟨c, ?_⟩
    rw [hcirc]
    exact hc
  let cl : (l : Fin C.cs.lookups.size) → LogupChunkedArgument (Fr p) :=
    fun l => Classical.choose (hchunk l)
  have hcl : ∀ l : Fin C.cs.lookups.size,
      (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok (cl l) :=
    fun l => Classical.choose_spec (hchunk l)
  let env : PolyEnv (Fr p) := extractEnv (P := P) C τ N ms ρ ch.user inst
  let w : Assignment (Fr p) := extract (P := P) C τ N ms ρ
  have hI : Interpolates env (C.tables ch.user inst w) C.n :=
    interpolates_extractEnv_of_keyOf (P := P) hK ms ρ ch.user inst
  -- Early-round bad sets.
  let badThetaC : Set (Fr p) := ⋃ l : Fin C.cs.lookups.size,
    Midfall.Security.Logup.badTheta C.usable
      (Midfall.Security.Logup.lookupRows C ch.user inst w (cl l))
  let badBetaC : Set (Fr p) := ⋃ l : Fin C.cs.lookups.size,
    Midfall.Security.Logup.badBeta C.usable C.n (LookupChunks.chunkOf (cl l))
      (Midfall.Security.Logup.lookupRows C ch.user inst w (cl l)) ch.θ
      (fun i => (ρ.poly (idxLookupMC C l.1)).eval (C.ω ^ i))
  let htag := firstSimple_index_lt_fixedCommitments (P := P) hK
  by_cases hEarly :
      ch.θ ∈ thetaBad env C ∨ ch.trash ∈ badTrashAll env C.cs C.n ∨
      ch.y ∈ badY env.ω C.n (flatIdentities env C ρ.poly ch) ∨
      ch.x ∈ badX env.ω C.n
        (combine (flatIdentities env C ρ.poly ch) ch.y) (limbPolys C F ρ.poly) ∨
      ch.β ∈ permBetaBad env C ∨ ch.γ ∈ permGammaBad env C ch.β ∨
      ch.θ ∈ badThetaC ∨ ch.β ∈ badBetaC
  · rcases hEarly with hθ | htr | hy | hx | hβP | hγ | hθC | hβC
    · exact outcome_of_mem_thetaBad base E C F vk τ N inst ms ρ H ch hK hchAbs hθ
    · exact outcome_of_mem_badTrashAll base E C F vk τ N inst ms ρ H ch hK hchAbs htr
    · exact outcome_of_mem_badY base E C F vk τ N inst ms ρ H ch hK hchAbs
        (yGuard_of_keyOf (P := P) hK ms ρ ch inst) hy
    · exact outcome_of_mem_badX base E C F vk τ N inst ms ρ H ch hK hchAbs
        (xGuard_of_keyOf (P := P) hK ms ρ ch inst hdegX) hx
    · exact outcome_of_mem_permBetaBad base E C F vk τ N inst ms ρ H ch hK hchAbs hβP
    · exact outcome_of_mem_permGammaBad base E C F vk τ N inst ms ρ H ch hK hchAbs hγ
    · exact outcome_of_mem_thetaBad base E C F vk τ N inst ms ρ H ch hK hchAbs
        (badTheta_chunked_subset_thetaBad C ch inst ms ρ env w cl hK rfl hI hcl hWidth ch.θ hθC)
    · exact outcome_of_mem_chunked_badBeta base E C F vk τ N inst ms ρ H ch cl hK hchAbs
        hcl hβC
  · push_neg at hEarly
    obtain ⟨hθT, htr, hy, hx, hβP, hγ, hθC, hβC⟩ := hEarly
    -- `x ^ vk.n ≠ 1` from the exclusion of `badX`.
    have hxPower : ch.x ^ vk.n ≠ 1 := by
      have hxC : ch.x ^ C.n ≠ 1 := x_pow_ne_one_of_not_badX env C.n hx
      have hvn : vk.n = C.n := by
        rw [VerifyingKey.n, hK.domain.rows, Circuit.n]
      simpa [hvn] using hxC
    -- Apply the opening outcome.  Equal commitments with unequal assigned polynomials are the
    -- root event; otherwise their consistency follows and no C32 side condition is needed.
    by_cases hCollision : ClaimInconsistent V.queries
        (fun k => queryPoly C F vk ch ρ.poly V.ids.toList k)
    · exact outcome_of_claimCollision base E C F vk τ N ch inst ms pr ρ V chPrefix ρ.poly
        (claimPoly V.queries (fun k => queryPoly C F vk ch ρ.poly V.ids.toList k))
        hK hfixSize hqLimbs hA hpr hch hprefix rfl rfl hms hCollision
    · have hCongr : ∀ (k k' : ℕ) (c c' : Fr p × G₁ × Fr p),
          V.queries[k]? = some c → V.queries[k']? = some c' →
          c.2.1 = c'.2.1 →
          queryPoly C F vk ch ρ.poly V.ids.toList k =
            queryPoly C F vk ch ρ.poly V.ids.toList k' := by
        intro k k' c c' hk hk' hcom
        by_contra hne
        obtain ⟨hklt, hck⟩ := List.getElem?_eq_some_iff.mp hk
        obtain ⟨hk'lt, hck'⟩ := List.getElem?_eq_some_iff.mp hk'
        apply hCollision
        exact ⟨{
          k := k
          k' := k'
          hk := hklt
          hk' := hk'lt
          com := by simpa [hck, hck'] using hcom
          polyNe := hne }⟩
      refine outcome_of_opening base E C F vk τ N ch inst ms pr ρ V chPrefix ρ.poly
        (claimPoly V.queries (fun k => queryPoly C F vk ch ρ.poly V.ids.toList k))
        (ρ.poly (idxFCom vk F)) (pointPolyOf ms ρ.poly pr.pi) x3raw
        hK hK.cs hA hpr hch hprefix rfl rfl hCollision hExp hfc hpi rfl rfl hqlen hx3 ?_
      intro hTrue
      have hForms := formsEnv_of_absClaimsTrue E C F vk τ N inst ms ρ pr V ch chPrefix
        hch hK hfixSize hms hpr hA hCongr hinst hxPower hTrue
      have hPolyEq := claimPoly_linCom_of_congr (P := P) ρ hA hCongr
      have hlinEval := claimsTrue_linEval_of_polyEq (P := P) ρ hA hTrue hPolyEq
      exact satisfied_of_abs C ch inst ms ρ pr V env hK hD hA hfixSize hms hpr rfl hqLimbs
        hForms hxPower htag hlinEval htr hy hx hβP hγ cl hcl hθC hβC

end Midfall.Security.Assembly
