import MidfallSecurity.Assembly.OpeningOutcome
import MidfallSecurity.Assembly.ChallengesRoundtrip

/-!
# Assembly.LayerOutcome: early rounds from layer bad sets to `Outcome`

The layers B–D take a challenge outside an unguarded bad set (`badTrashAll`, `badY`, `badX`,
`permBetaBad`, `permGammaBad`, `badTheta`, `badBeta`) to conclude the relation.  To combine them
with the `Outcome` disjunction, the T3 assembly needs the contrapositive: membership in the
unguarded bad set gives `Layers.BadChallenge` of the concrete pending record.  This file proves
those lifts for the six early rounds (`θ, β, γ, trash, y, x`), using the branch equalities of
`Assembly.AbsSound`, the challenge-list roundtrip of `Assembly.ChallengesRoundtrip`, and the
message/environment equivalence of the prefixes `squeezeMsgPrefix` and
`challengeList … .take j`.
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

private theorem getD_take_of_lt {α : Type} {l : List α} {j i : ℕ} {d : α} (h : i < j) :
    (l.take j).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]

/-- The ten named challenges in the order of `challengeList`. -/
private def namedChallenges (ch : Challenges (Fr p)) : List (Fr p) :=
  [ch.θ, ch.β, ch.γ, ch.trash, ch.y, ch.x, ch.x1, ch.x2, ch.x3, ch.x4]

private theorem challengeList_eq_user_append (vk : VerifyingKey (Fr p) G₁)
    {C : Circuit (Fr p)} (ch : Challenges (Fr p)) (hcs : vk.cs = C.cs) :
    Midfall.Security.challengeList vk ch =
      ((userIdxOf C.cs).map fun i => ch.user.getD i 0) ++ namedChallenges ch := by
  unfold Midfall.Security.challengeList namedChallenges userIdxOf
  rw [hcs]

private theorem challengeList_named_getElem (vk : VerifyingKey (Fr p) G₁)
    {C : Circuit (Fr p)} (ch : Challenges (Fr p)) (hcs : vk.cs = C.cs) (k : ℕ)
    (hk : k < 10) :
    (Midfall.Security.challengeList vk ch)[uLenOf C.cs + k]? =
      some ((namedChallenges ch)[k]'hk) := by
  rw [challengeList_eq_user_append vk ch hcs]
  unfold uLenOf
  simp [List.getElem?_append, namedChallenges, hk]

private theorem challengeList_named_getElem' (vk : VerifyingKey (Fr p) G₁)
    {C : Circuit (Fr p)} (ch : Challenges (Fr p)) (hcs : vk.cs = C.cs) (k : ℕ)
    (hk : k < 10) {v : Fr p} (hv : (namedChallenges ch)[k]'hk = v) :
    (Midfall.Security.challengeList vk ch)[uLenOf C.cs + k]? = some v := by
  rw [challengeList_named_getElem vk ch hcs k hk, hv]

private theorem chOfPrefix_challengeList_eq {H : Hash} {E : VerifierEnv p G₁ G₂ Gₜ}
    {F : Features} {vk : VerifyingKey (Fr p) G₁} {C : Circuit (Fr p)}
    {inst : Array (Fr p)} {ms : List (Msg (Fr p) G₁)} {ch : Challenges (Fr p)}
    (hcs : vk.cs = C.cs) (hch : ch = Abs.challenges H E F vk inst ms) :
    chOfPrefix C.cs (Midfall.Security.challengeList vk ch) = ch := by
  subst hch
  exact chOfPrefix_challengeList_of_abs H E F vk inst ms hcs

private theorem userArrOf_challengeList_take (vk : VerifyingKey (Fr p) G₁)
    {C : Circuit (Fr p)} (ch : Challenges (Fr p)) (hcs : vk.cs = C.cs) (j : ℕ)
    (hj : uLenOf C.cs ≤ j) :
    userArrOf C.cs ((Midfall.Security.challengeList vk ch).take j) =
      userArrOf C.cs (Midfall.Security.challengeList vk ch) := by
  unfold userArrOf
  congr 1
  rw [List.take_take]
  have hmin : min (uLenOf C.cs) j = uLenOf C.cs := Nat.min_eq_left hj
  rw [hmin]

private theorem envOf_eq_extractEnv {H : Hash} {E : VerifierEnv p G₁ G₂ Gₜ}
    {F : Features} {vk : VerifyingKey (Fr p) G₁} {C : Circuit (Fr p)}
    {τ : Fr p} {N : ℕ} {inst : Array (Fr p)} {ms : List (Msg (Fr p) G₁)}
    {ρ : Reps (P := P) τ N ms} {ch : Challenges (Fr p)}
    (hcs : vk.cs = C.cs) (hch : ch = Abs.challenges H E F vk inst ms)
    (j : ℕ) (hj : uLenOf C.cs ≤ j) :
    envOf C inst ρ.poly ((Midfall.Security.challengeList vk ch).take j) =
      extractEnv (P := P) C τ N ms ρ ch.user inst := by
  have hfull := chOfPrefix_challengeList_eq hcs hch
  have huser : userArrOf C.cs (Midfall.Security.challengeList vk ch) = ch.user := by
    have := congrArg Challenges.user hfull
    simpa [chOfPrefix] using this
  have htake := userArrOf_challengeList_take vk ch hcs j hj
  unfold envOf extractEnv advicePolyOf
  rw [htake, huser]
  rfl

private theorem flatIdentities_congr (env : PolyEnv (Fr p)) (C : Circuit (Fr p))
    (polys : ℕ → Polynomial (Fr p)) {ch1 ch2 : Challenges (Fr p)}
    (hθ : ch1.θ = ch2.θ) (hβ : ch1.β = ch2.β) (hγ : ch1.γ = ch2.γ)
    (htr : ch1.trash = ch2.trash) :
    flatIdentities env C polys ch1 = flatIdentities env C polys ch2 := by
  unfold flatIdentities permIdentitiesC lookupIdentitiesC trashIdentitiesC
  simp only [hθ, hβ, hγ, htr]

private theorem challengeList_getD_named (vk : VerifyingKey (Fr p) G₁)
    {C : Circuit (Fr p)} (ch : Challenges (Fr p)) (hcs : vk.cs = C.cs) (k : ℕ)
    (hk : k < 10) :
    (Midfall.Security.challengeList vk ch).getD (uLenOf C.cs + k) 0 =
      (namedChallenges ch)[k]'hk := by
  rw [List.getD_eq_getElem?_getD, challengeList_named_getElem vk ch hcs k hk]
  rfl

private theorem badSet_trash_eq (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p))
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p))
    (hcs : vk.cs = C.cs) :
    badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst
        (uLenOf C.cs + 3) ms polys chPrefix =
      badTrashAll (envOf C inst polys chPrefix) C.cs C.n := by
  have h0 : uLenOf C.cs + 3 ≠ uLenOf C.cs := by omega
  have h1 : uLenOf C.cs + 3 ≠ uLenOf C.cs + 1 := by omega
  have h2 : uLenOf C.cs + 3 ≠ uLenOf C.cs + 2 := by omega
  simp only [badSet, hcs, if_true, if_false, h0, h1, h2]

/-- Membership in the LogUp `θ` bad set gives `Layers.BadChallenge`. -/
theorem badChallenge_of_mem_thetaBad
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (H : Hash) (ch : Challenges (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hch : ch = Abs.challenges H E F vk inst ms)
    (hbad : ch.θ ∈ thetaBad (extractEnv (P := P) C τ N ms ρ ch.user inst) C) :
    (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) base)).BadChallenge E C F vk τ N inst ms ρ ch := by
  have hcs := hK.cs
  let j := uLenOf C.cs
  have hmem : ch.θ ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk N inst j (squeezeMsgPrefix vk F j ms) ρ.poly
      ((Midfall.Security.challengeList vk ch).take j) := by
    show ch.θ ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst
      (uLenOf C.cs) (squeezeMsgPrefix vk F (uLenOf C.cs) ms) ρ.poly
      ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs))
    rw [badSet_theta_eq E C F vk N inst (squeezeMsgPrefix vk F (uLenOf C.cs) ms)
      ρ.poly ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs)) hcs]
    rw [envOf_eq_extractEnv (C := C) (τ := τ) (N := N) (inst := inst) (ms := ms)
      (ρ := ρ) (H := H) hcs hch (uLenOf C.cs) (le_refl _)]
    exact hbad
  have hv : (Midfall.Security.challengeList vk ch)[j]? = some ch.θ := by
    have h := challengeList_named_getElem vk ch hcs 0 (by omega)
    simpa [j, namedChallenges] using h
  have hj : j < roundsC C := by unfold roundsC j; omega
  exact badChallenge_of_mem_badSet_sound base E C F vk τ N inst ms ρ ch j ch.θ hj hv hmem

/-- Membership in the permutation+LogUp `β` bad set gives `Layers.BadChallenge`. -/
theorem badChallenge_of_mem_betaBad
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (H : Hash) (ch : Challenges (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hch : ch = Abs.challenges H E F vk inst ms)
    (hbad : ch.β ∈ betaBad (extractEnv (P := P) C τ N ms ρ ch.user inst) C ch.θ ρ.poly) :
    (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) base)).BadChallenge E C F vk τ N inst ms ρ ch := by
  have hcs := hK.cs
  let j := uLenOf C.cs + 1
  have hθprefix : (chOfPrefix C.cs
      ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 1))).θ = ch.θ := by
    show ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 1)).getD
      (uLenOf C.cs) 0 = ch.θ
    rw [getD_take_of_lt (by omega : uLenOf C.cs < uLenOf C.cs + 1)]
    have h := challengeList_getD_named vk ch hcs 0 (by omega)
    simpa [namedChallenges] using h
  have hmem : ch.β ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk N inst j (squeezeMsgPrefix vk F j ms) ρ.poly
      ((Midfall.Security.challengeList vk ch).take j) := by
    show ch.β ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst
      (uLenOf C.cs + 1) (squeezeMsgPrefix vk F (uLenOf C.cs + 1) ms) ρ.poly
      ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 1))
    rw [badSet_beta_eq E C F vk N inst (squeezeMsgPrefix vk F (uLenOf C.cs + 1) ms)
      ρ.poly ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 1)) hcs]
    rw [envOf_eq_extractEnv (C := C) (τ := τ) (N := N) (inst := inst) (ms := ms)
      (ρ := ρ) (H := H) hcs hch (uLenOf C.cs + 1) (by omega), hθprefix]
    exact hbad
  have hv : (Midfall.Security.challengeList vk ch)[j]? = some ch.β := by
    have h := challengeList_named_getElem vk ch hcs 1 (by omega)
    simpa [j, namedChallenges] using h
  have hj : j < roundsC C := by unfold roundsC j; omega
  exact badChallenge_of_mem_badSet_sound base E C F vk τ N inst ms ρ ch j ch.β hj hv hmem

/-- Membership in the permutation `γ` bad set gives `Layers.BadChallenge`. -/
theorem badChallenge_of_mem_gammaBad
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (H : Hash) (ch : Challenges (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hch : ch = Abs.challenges H E F vk inst ms)
    (hbad : ch.γ ∈ gammaBad (extractEnv (P := P) C τ N ms ρ ch.user inst) C ch.β) :
    (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) base)).BadChallenge E C F vk τ N inst ms ρ ch := by
  have hcs := hK.cs
  let j := uLenOf C.cs + 2
  have hβprefix : (chOfPrefix C.cs
      ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 2))).β = ch.β := by
    show ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 2)).getD
      (uLenOf C.cs + 1) 0 = ch.β
    rw [getD_take_of_lt (by omega : uLenOf C.cs + 1 < uLenOf C.cs + 2)]
    have h := challengeList_getD_named vk ch hcs 1 (by omega)
    simpa [namedChallenges] using h
  have hmem : ch.γ ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk N inst j (squeezeMsgPrefix vk F j ms) ρ.poly
      ((Midfall.Security.challengeList vk ch).take j) := by
    show ch.γ ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst
      (uLenOf C.cs + 2) (squeezeMsgPrefix vk F (uLenOf C.cs + 2) ms) ρ.poly
      ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 2))
    rw [badSet_gamma_eq E C F vk N inst (squeezeMsgPrefix vk F (uLenOf C.cs + 2) ms)
      ρ.poly ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 2)) hcs]
    rw [envOf_eq_extractEnv (C := C) (τ := τ) (N := N) (inst := inst) (ms := ms)
      (ρ := ρ) (H := H) hcs hch (uLenOf C.cs + 2) (by omega), hβprefix]
    exact hbad
  have hv : (Midfall.Security.challengeList vk ch)[j]? = some ch.γ := by
    have h := challengeList_named_getElem vk ch hcs 2 (by omega)
    simpa [j, namedChallenges] using h
  have hj : j < roundsC C := by unfold roundsC j; omega
  exact badChallenge_of_mem_badSet_sound base E C F vk τ N inst ms ρ ch j ch.γ hj hv hmem

/-- Membership in the trash bad set gives `Layers.BadChallenge`. -/
theorem badChallenge_of_mem_badTrashAll
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (H : Hash) (ch : Challenges (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hch : ch = Abs.challenges H E F vk inst ms)
    (hbad : ch.trash ∈ badTrashAll (extractEnv (P := P) C τ N ms ρ ch.user inst)
      C.cs C.n) :
    (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) base)).BadChallenge E C F vk τ N inst ms ρ ch := by
  have hcs := hK.cs
  let j := uLenOf C.cs + 3
  have hmem : ch.trash ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk N inst j (squeezeMsgPrefix vk F j ms) ρ.poly
      ((Midfall.Security.challengeList vk ch).take j) := by
    show ch.trash ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst
      (uLenOf C.cs + 3) (squeezeMsgPrefix vk F (uLenOf C.cs + 3) ms) ρ.poly
      ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 3))
    rw [badSet_trash_eq E C F vk N inst (squeezeMsgPrefix vk F (uLenOf C.cs + 3) ms)
      ρ.poly ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 3)) hcs]
    rw [envOf_eq_extractEnv (C := C) (τ := τ) (N := N) (inst := inst) (ms := ms)
      (ρ := ρ) (H := H) hcs hch (uLenOf C.cs + 3) (by omega)]
    exact hbad
  have hv : (Midfall.Security.challengeList vk ch)[j]? = some ch.trash := by
    have h := challengeList_named_getElem vk ch hcs 3 (by omega)
    simpa [j, namedChallenges] using h
  have hj : j < roundsC C := by unfold roundsC j; omega
  exact badChallenge_of_mem_badSet_sound base E C F vk τ N inst ms ρ ch j ch.trash hj hv hmem

/-- Membership in the unguarded `badY` set gives `Layers.BadChallenge`, assuming the length
    guard of `yBad` on the extracted environment. -/
theorem badChallenge_of_mem_badY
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
    (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) base)).BadChallenge E C F vk τ N inst ms ρ ch := by
  have hcs := hK.cs
  let j := uLenOf C.cs + 4
  let env := extractEnv (P := P) C τ N ms ρ ch.user inst
  -- the prefix fields agree with `ch` on θ, β, γ, trash
  have hθ : (chOfPrefix C.cs
      ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 4))).θ = ch.θ := by
    show ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 4)).getD
      (uLenOf C.cs) 0 = ch.θ
    rw [getD_take_of_lt (by omega : uLenOf C.cs < uLenOf C.cs + 4)]
    have h := challengeList_getD_named vk ch hcs 0 (by omega)
    simpa [namedChallenges] using h
  have hβ : (chOfPrefix C.cs
      ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 4))).β = ch.β := by
    show ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 4)).getD
      (uLenOf C.cs + 1) 0 = ch.β
    rw [getD_take_of_lt (by omega : uLenOf C.cs + 1 < uLenOf C.cs + 4)]
    have h := challengeList_getD_named vk ch hcs 1 (by omega)
    simpa [namedChallenges] using h
  have hγ : (chOfPrefix C.cs
      ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 4))).γ = ch.γ := by
    show ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 4)).getD
      (uLenOf C.cs + 2) 0 = ch.γ
    rw [getD_take_of_lt (by omega : uLenOf C.cs + 2 < uLenOf C.cs + 4)]
    have h := challengeList_getD_named vk ch hcs 2 (by omega)
    simpa [namedChallenges] using h
  have htr : (chOfPrefix C.cs
      ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 4))).trash = ch.trash := by
    show ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 4)).getD
      (uLenOf C.cs + 3) 0 = ch.trash
    rw [getD_take_of_lt (by omega : uLenOf C.cs + 3 < uLenOf C.cs + 4)]
    have h := challengeList_getD_named vk ch hcs 3 (by omega)
    simpa [namedChallenges] using h
  have hmem : ch.y ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk N inst j (squeezeMsgPrefix vk F j ms) ρ.poly
      ((Midfall.Security.challengeList vk ch).take j) := by
    show ch.y ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst
      (uLenOf C.cs + 4) (squeezeMsgPrefix vk F (uLenOf C.cs + 4) ms) ρ.poly
      ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 4))
    rw [badSet_y_eq E C F vk N inst (squeezeMsgPrefix vk F (uLenOf C.cs + 4) ms)
      ρ.poly ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 4)) hcs]
    have henv := envOf_eq_extractEnv (C := C) (τ := τ) (N := N) (inst := inst) (ms := ms)
      (ρ := ρ) (H := H) hcs hch (uLenOf C.cs + 4) (by omega)
    have hflat : flatIdentities (envOf C inst ρ.poly
        ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 4))) C ρ.poly
        (chOfPrefix C.cs ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 4))) =
        flatIdentities env C ρ.poly ch := by
      rw [henv]
      exact flatIdentities_congr env C ρ.poly hθ hβ hγ htr
    unfold yBad
    dsimp only
    rw [hflat, dif_pos hguard]
    exact hbad
  have hv : (Midfall.Security.challengeList vk ch)[j]? = some ch.y := by
    have h := challengeList_named_getElem vk ch hcs 4 (by omega)
    simpa [j, namedChallenges] using h
  have hj : j < roundsC C := by unfold roundsC j; omega
  exact badChallenge_of_mem_badSet_sound base E C F vk τ N inst ms ρ ch j ch.y hj hv hmem

/-- Membership in the unguarded `badX` set gives `Layers.BadChallenge`, assuming the primitive
    root and residual-degree guard of `xBad` on the extracted environment. -/
theorem badChallenge_of_mem_badX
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
    (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) base)).BadChallenge E C F vk τ N inst ms ρ ch := by
  have hcs := hK.cs
  let j := uLenOf C.cs + 5
  let env := extractEnv (P := P) C τ N ms ρ ch.user inst
  have hθ : (chOfPrefix C.cs
      ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 5))).θ = ch.θ := by
    show ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 5)).getD
      (uLenOf C.cs) 0 = ch.θ
    rw [getD_take_of_lt (by omega : uLenOf C.cs < uLenOf C.cs + 5)]
    have h := challengeList_getD_named vk ch hcs 0 (by omega)
    simpa [namedChallenges] using h
  have hβ : (chOfPrefix C.cs
      ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 5))).β = ch.β := by
    show ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 5)).getD
      (uLenOf C.cs + 1) 0 = ch.β
    rw [getD_take_of_lt (by omega : uLenOf C.cs + 1 < uLenOf C.cs + 5)]
    have h := challengeList_getD_named vk ch hcs 1 (by omega)
    simpa [namedChallenges] using h
  have hγ : (chOfPrefix C.cs
      ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 5))).γ = ch.γ := by
    show ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 5)).getD
      (uLenOf C.cs + 2) 0 = ch.γ
    rw [getD_take_of_lt (by omega : uLenOf C.cs + 2 < uLenOf C.cs + 5)]
    have h := challengeList_getD_named vk ch hcs 2 (by omega)
    simpa [namedChallenges] using h
  have htr : (chOfPrefix C.cs
      ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 5))).trash = ch.trash := by
    show ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 5)).getD
      (uLenOf C.cs + 3) 0 = ch.trash
    rw [getD_take_of_lt (by omega : uLenOf C.cs + 3 < uLenOf C.cs + 5)]
    have h := challengeList_getD_named vk ch hcs 3 (by omega)
    simpa [namedChallenges] using h
  have hy : (chOfPrefix C.cs
      ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 5))).y = ch.y := by
    show ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 5)).getD
      (uLenOf C.cs + 4) 0 = ch.y
    rw [getD_take_of_lt (by omega : uLenOf C.cs + 4 < uLenOf C.cs + 5)]
    have h := challengeList_getD_named vk ch hcs 4 (by omega)
    simpa [namedChallenges] using h
  have hmem : ch.x ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk N inst j (squeezeMsgPrefix vk F j ms) ρ.poly
      ((Midfall.Security.challengeList vk ch).take j) := by
    show ch.x ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst
      (uLenOf C.cs + 5) (squeezeMsgPrefix vk F (uLenOf C.cs + 5) ms) ρ.poly
      ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 5))
    rw [badSet_x_eq E C F vk N inst (squeezeMsgPrefix vk F (uLenOf C.cs + 5) ms)
      ρ.poly ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 5)) hcs]
    have henv := envOf_eq_extractEnv (C := C) (τ := τ) (N := N) (inst := inst) (ms := ms)
      (ρ := ρ) (H := H) hcs hch (uLenOf C.cs + 5) (by omega)
    have hflat : flatIdentities (envOf C inst ρ.poly
        ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 5))) C ρ.poly
        (chOfPrefix C.cs ((Midfall.Security.challengeList vk ch).take (uLenOf C.cs + 5))) =
        flatIdentities env C ρ.poly ch := by
      rw [henv]
      exact flatIdentities_congr env C ρ.poly hθ hβ hγ htr
    unfold xBad
    dsimp only
    rw [hflat, hy, henv, dif_pos hguard]
    exact hbad
  have hv : (Midfall.Security.challengeList vk ch)[j]? = some ch.x := by
    have h := challengeList_named_getElem vk ch hcs 5 (by omega)
    simpa [j, namedChallenges] using h
  have hj : j < roundsC C := by unfold roundsC j; omega
  exact badChallenge_of_mem_badSet_sound base E C F vk τ N inst ms ρ ch j ch.x hj hv hmem

end Midfall.Security.Assembly
