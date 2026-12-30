import MidfallSecurity.Assembly.Bad
import MidfallSecurity.Assembly.Layers
import MidfallSecurity.Assembly.AbsConverseFull
import MidfallSecurity.Assembly.SoundCore
import MidfallSecurity.Assembly.KnowledgeSound
import MidfallSecurity.Assembly.Ivc
import MidfallSecurity.Assembly.T5
import MidfallSecurity.Code.Canonical
import MidfallSecurity.Code.InputsBound
import MidfallSecurity.Code.KeyCheck
import MidfallSecurity.Code.KeyCheckExamples
import MidfallSecurity.Code.NoPanic
import MidfallSecurity.Witness.FullCore

/-!
# Assembly.Headline: the headline theorems (T1 to T12, BadSetsSmall, KnownSecretForgery)

This file lists the headline results with their own binders (proposal C21).  At the present
state it contains T1, T2, T4, T4', T3, T3', T5, T6, T7, T8 (both), T9 (both), T10, T11, T12
and `BadSetsSmall`.
-/

set_option autoImplicit false

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference
open Midfall.Security Midfall.Security.Code Midfall.Security.Witness

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **T1** (refinement, both directions), at `Layers.ofLayers`, for every pending record.
    The left-to-right direction is `refinement_mp_ofLayers`; the converse
    `AbsRefinesVerify` is proved in `Assembly.AbsConverseFull`. -/
theorem t1_headline (pend : Pending p G₁ G₂ Gₜ) :
    Statements.Refinement (Layers.ofLayers pend) :=
  refinement_ofLayers_of (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
    absRefinesVerify_full pend

/-- **T2** (verifier-side completeness), at `Layers.ofLayers`, for every pending record. -/
theorem t2_headline (pend : Pending p G₁ G₂ Gₜ) :
    Statements.VerifierComplete (Layers.ofLayers pend) :=
  verifierComplete_ofLayers pend

/-- **T4** (knowledge soundness) at the concrete Reference game record. -/
theorem t4_headline :
    Statements.KnowledgeSound (Layers.ofLayers
      (gamePending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P))) :=
  knowledgeSound

/-- **T4′** (plain NP corollary) at the concrete Reference game record. -/
theorem t4prime_headline :
    Statements.KnowledgeSoundPlain (Layers.ofLayers
      (gamePending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P))) :=
  knowledgeSoundPlain

/-- **T3** (deterministic soundness core), with the approved C28 schedule hypothesis and
    C29–C31 conditions carried by `KeyOf`. -/
theorem t3_headline (base : Pending p G₁ G₂ Gₜ) :
    Statements.SoundCore (Layers.ofLayers
      (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) base)) := by
  intro E H F params vk τ N C hE hD hs hK inst ms ρ hn hni hms hv
  exact soundCore_of_pieces base E H F params vk τ N C hE hD hs hK inst ms ρ
    (Abstract.Abs.challenges H E F vk inst ms) (Midfall.Security.Abstract.Abs.parse vk F ms) rfl rfl hn hni hms hv

/-- **T3′** (deterministic soundness core for `Reference.verify`). -/
theorem t3prime_headline (base : Pending p G₁ G₂ Gₜ) :
    Statements.SoundCoreReference (Layers.ofLayers
      (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) base)) :=
  soundCoreReference_of_soundCore _ (t3_headline base)

/-- **T7** (contract corollary). -/
theorem t7_headline (base : Pending p G₁ G₂ Gₜ) :
    Statements.ContractSoundCore (Layers.ofLayers
      (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) base)) :=
  contractSoundCore_of_soundCore _ (t3_headline base)

/-- **T5** (deferred-check soundness of the accumulator). -/
theorem t5_headline :
    Statements.DeferredCheckSound (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) :=
  t5

/-- **T6** (depth-bounded recursion), at the concrete statement of proposal C20. -/
theorem t6_headline :
    Statements.IvcDepthBounded (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) :=
  ivcDepthBounded_of_ivc

/-- **T8**, joint non-vacuity witness at the toy field `ZMod 7681`. -/
theorem t8_jointWitness :
    Statements.JointWitness (p := 7681) (G₁ := G) (G₂ := G) (Gₜ := G) :=
  jointWitness

/-- **T8**, the known-secret forgery at `Layers.ofLayers`, for every pending record. -/
theorem t8_knownSecretForgery (pend : Pending 7681 G G G) :
    Statements.KnownSecretForgery (Layers.ofLayers pend) :=
  full_knownSecretForgery pend

/-- **T9, first half**: the key checker `keyCheck` is sound. -/
theorem t9_keyCheckSound :
    Statements.KeyCheckSound (p := p) keyCheck :=
  keyCheck_sound

local instance factPrime97 : Fact (Nat.Prime 97) := ⟨by norm_num⟩

/-- **T9, second half on the wide example circuit**: the checker accepts a circuit with a gate,
a lookup, a permutation and a selector, computed by the kernel. -/
theorem t9_keyCheckAccepts_wide :
    Statements.KeyCheckAccepts (p := 97) keyCheck
      (Midfall.Security.KeyCheckExamples.wide) :=
  Midfall.Security.KeyCheckExamples.keyCheck_wide

/-- The schedule of `Layers.ofLayers` is T11's concrete point schedule. -/
theorem schedule_ofLayers (pend : Pending p G₁ G₂ Gₜ) :
    (Layers.ofLayers pend).schedule = pointSchedule (p := p) (G₁ := G₁) := by
  funext vk F inst
  rfl

/-- **T10** (which panics remain on adversarial input), with the planner's query checks
    carried by `KeyOf` (approved proposal C24). -/
theorem t10_headline :
    Statements.NoPanic (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) := by
  intro E H F params vk C τ N hE hK inst π site hni h
  exact noPanic_of_gaps E H F params vk C τ N hE hK
    ⟨hK.adviceQueriesBound, hK.fixedQueriesBound, hK.permQueried⟩ inst π site hni h

/-- **T11** (canonical proof encoding) at `Layers.ofLayers`, for every pending record. -/
theorem t11_canonicalProof (pend : Pending p G₁ G₂ Gₜ) :
    Statements.CanonicalProof (Layers.ofLayers pend) :=
  canonicalProof _ (schedule_ofLayers pend)

/-- **T12** (public inputs bound by the chain), at the chain's digests and queries. -/
theorem t12_inputsBound :
    Statements.InputsBound (P := P) runDigests
      (fun H E F vk inst ms => Abstract.queriesOf H E vk F inst ms) :=
  inputsBound

/-- **Bad sets are small** at the pending record of `Bad.badPending`. -/
theorem badSetsSmall_headline :
    Statements.BadSetsSmall (Layers.ofLayers
      (badPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P))) :=
  badSetsSmall_ofLayers

end Midfall.Security.Assembly
