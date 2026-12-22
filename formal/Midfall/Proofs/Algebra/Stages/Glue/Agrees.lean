import Midfall.Proofs.Algebra.Stages.Glue.Chain
import Midfall.Proofs.Algebra.Stages.QuotientQueries
import Midfall.Proofs.Algebra.Stages.Split
import Midfall.Proofs.Algebra.Stages.TranscriptV

/-!
# Midfall.Proofs.Algebra.Stages.Glue.Agrees: the stages agree with the Rust run

## Purpose
The comparison statements put together: the theorems of the groups V1, V2, V4, V5 and V6 of
docs/STAGES.md, each as its group states it, give the record `StageAgrees` of `Split.lean` for the
typed stages of a plan (`stagesOf`), hence the two `main` fields of `Agrees`. Every seam is checked
by Lean: the relation after the first half (`FirstHalf`) and the relation on the queries
(`QueriesMatch`) are the same ones in every group, at the same typed values.
Layer: algebra (SPEC §10), part 2.

## Main definitions
* `M1Of`, `M2Of`: the two relations of `StageAgrees` for a plan.
* `VThms`: the comparison statements of the groups V2, V4, V5 and V6, one field each.
* `AgreesFacts`: the facts about the plan that the seams use.

## Main statements
* `stageAgrees_of`: `StageAgrees` for `stagesOf`.

## Proof strategy
Field by field. The theorems of V1 are applied here. The others are fields of `VThms`, in the form
that `StageAgrees` needs: from the relation after the first half and the value of the Lagrange
block, without the setting `QComp` in which `linearize_ok` is stated.

## Assumptions
None: the comparison statements (`VThms`) and the facts (`AgreesFacts`) are hypotheses here. Both
are proved for every generated contract: `vThms_gen` (`Midfall/Proofs/Algebra/Main.lean`) and
`agreesFacts_gen` (`Glue/ChainGen.lean`).

## Not covered
The proofs of the comparison statements: `Stages/Entry/Lagrange.lean` (V2), `Stages/QuotientV/`
(V4, V5), `Stages/OpeningRef.lean` (V6).

## References
docs/STAGES.md §4 and §7; `Split.lean` (`StageAgrees`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Reference.Schedule
open Midfall.Gen (Plan QuotientBlock)

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

variable (E : VerifierEnv r G₁ G₂ Gₜ) (H : Halo2.Hash) (F : Features) (p : Plan)
  (vk : VerifyingKey (Fr r) G₁) (gen : G₁)

/-- The relation after the first half: `FirstHalf`. -/
abbrev M1Of : Array (Fr r) → Reads (Fr r) G₁ → VerifierTrace (Fr r) G₁ →
    Verifier.AlgebraRead (Fr r) G₁ → Transcript → Prop :=
  FirstHalf E H F p vk

/-- The relation on the opening queries: `QueriesMatch` at the typed quotient values and the two
    scalars of the linearization. -/
abbrev M2Of (rd : Reads (Fr r) G₁) (lg : Lagr (Fr r)) (qs : Array (VerifierQuery (Fr r) G₁)) :
    Prop :=
  QueriesMatch p vk rd (quotientT p vk frDelta rd lg) (linStage p.lin.k rd.x) qs

/-- **The comparison statements of the groups V2, V4, V5 and V6**, in the form that `StageAgrees`
    needs. A field names the theorem that proves it; `vThms_gen`
    (`Midfall/Proofs/Algebra/Main.lean`) puts them in, for every generated contract. -/
structure VThms : Prop where
  /-- V2: `lagrange_none` (`Stages/Entry/Lagrange.lean`). -/
  lagrange_none : ∀ inst rd tr alg t₁, FirstHalf E H F p vk inst rd tr alg t₁ →
    (lagrangeT p vk inst rd = none ↔ alg.x ^ vk.n = 1)
  /-- V4, V5: `linearize_ok` (`Stages/QuotientV/Linearize.lean`), with its setting `QComp` already
      applied. -/
  linearize_ok : ∀ inst rd tr alg t₁ lg qs, FirstHalf E H F p vk inst rd tr alg t₁ →
    lagrangeT p vk inst rd = some lg → linearizeAt E F vk inst tr alg = .ok qs →
    QueriesMatch p vk rd (quotientT p vk frDelta rd lg) (linStage p.protocol.k rd.x) qs
  /-- V4, V5: `linearize_err` (`Stages/QuotientV/Linearize.lean`). -/
  linearize_err : ∀ inst rd tr alg t₁ lg e, FirstHalf E H F p vk inst rd tr alg t₁ →
    lagrangeT p vk inst rd = some lg → linearizeAt E F vk inst tr alg = .error e →
    e = Fault.panic lookupInvertSite
  /-- V6: `opening_sound` (`Stages/OpeningRef.lean`), with the fields of `V6Hyp` that vary. -/
  opening_sound : ∀ inst rd q lin tr alg t₁ qs k, FirstHalf E H F p vk inst rd tr alg t₁ →
    QueriesMatch p vk rd q lin qs → openingT p vk gen rd q lin = some k →
    ∃ (g : DualMSM (Fr r) G₁ G₂ Gₜ) (t₂ : Transcript),
      openRun E F qs t₁ = .ok (g, t₂) ∧ g.left.eval = k.lhs ∧ g.right.eval = k.rhs ∧
        t₂.assertEmpty = .ok ()
  /-- V6: `opening_complete` (`Stages/OpeningRef.lean`). -/
  opening_complete : ∀ inst rd q lin tr alg t₁ qs (g : DualMSM (Fr r) G₁ G₂ Gₜ) t₂,
    FirstHalf E H F p vk inst rd tr alg t₁ → QueriesMatch p vk rd q lin qs →
    openRun E F qs t₁ = .ok (g, t₂) →
    openingT p vk gen rd q lin = some ⟨g.left.eval, g.right.eval⟩

/-- **The facts about the plan that the seams of the comparison use.** -/
structure AgreesFacts (ni : ℕ) : Prop where
  /-- The laws of the point codec. -/
  codec : G1CodecLaws E.g1
  /-- The facts of the key that the planner's checks give (`traceKey_of`,
      `Stages/TranscriptVKey.lean`). -/
  key : TraceKey vk F p.protocol
  /-- Each user phase of the plan has its list of challenges. -/
  fit : PhasesFit p
  /-- The plan's kinds are the schedule (`planKinds_eq_schedule`). -/
  kinds : planKinds p = schedule vk F
  /-- The public inputs are fewer than `2^31` (the Reference's cast). -/
  ni : ni < 2 ^ 31
  /-- The plan and the Reference cut challenges alike. -/
  cut : F.truncatedChallenges = p.input.render.truncatedChallenges

variable {E H F p vk gen}

/-- **The stages of a plan agree with the steps of the Rust run.**

    In words: with the relations `FirstHalf` and `QueriesMatch`, the eight comparison facts of
    `StageAgrees` hold for the typed stages of the plan `p`, on `ni` public inputs and messages of
    the scheduled kinds. The first three are the theorems of V1; the others are the fields of `hv`.
    Used by `agrees_gen` (`Midfall/Proofs/Algebra/Main.lean`). -/
theorem stageAgrees_of {ni : ℕ} (hv : VThms E H F p vk gen) (hf : AgreesFacts E F p vk ni) :
    StageAgrees E H F vk ni (schedule vk F) (stagesOf E.g1 gen H p vk) (M1Of E H F p vk)
      (M2Of p vk) where
  transcript_total := fun inst ms _ hk =>
    transcript_total E.g1 hf.fit vk.transcriptRepr inst ms hf.kinds hk
  run_ok := fun inst ms hn hk => by
    obtain ⟨rd, hrd⟩ := transcript_total (H := H) E.g1 hf.fit vk.transcriptRepr inst ms hf.kinds hk
    exact run_ok hf.codec hf.key inst (hn ▸ hf.ni) ms rd hrd
  mirror := fun inst ms rd tr alg t₁ hn _ hrd hrun =>
    mirror hf.codec hf.key inst (hn ▸ hf.ni) hf.cut ms rd tr alg t₁ hrd hrun
  lagrange_none := fun inst rd tr alg t₁ h => hv.lagrange_none inst rd tr alg t₁ h
  linearize_ok := fun inst rd tr alg t₁ lg qs h hl hq =>
    hv.linearize_ok inst rd tr alg t₁ lg qs h hl hq
  linearize_err := fun inst rd tr alg t₁ lg e h hl hq =>
    hv.linearize_err inst rd tr alg t₁ lg e h hl hq
  opening_sound := fun inst rd tr alg t₁ lg qs k h1 h2 hk => by
    obtain ⟨g, t₂, hr, hL, hR, he⟩ := hv.opening_sound inst rd _ _ tr alg t₁ qs k h1 h2 hk
    exact ⟨g, t₂, hr, he, hL, hR⟩
  opening_complete := fun inst rd tr alg t₁ lg qs g t₂ h1 h2 hr =>
    hv.opening_complete inst rd _ _ tr alg t₁ qs g t₂ h1 h2 hr

end

end Midfall.Proofs.Algebra.Stages
