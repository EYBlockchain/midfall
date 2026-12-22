import Midfall.Proofs.Algebra.Stages.OpeningMsm
import Midfall.Proofs.Algebra.Stages.OpeningRef.BuildQ
import Midfall.Proofs.Algebra.Stages.OpeningRef.Found
import Midfall.Proofs.Algebra.Stages.OpeningRef.Walk

/-!
# Midfall.Proofs.Algebra.Stages.OpeningRef: the opening agrees with the Reference

## Purpose
The typed opening `openingT` and the opening of the Reference verifier (`openRun`, a part of the
port of `multi_prepare`) accept the same proofs and give the same two points for the pairing. This
file puts the parts of the folder `OpeningRef` together. Layer: algebra (SPEC §10), part 2, group V6
of docs/STAGES.md.

    sets_nonempty ───────────────┐
    groups_ok ── buildQ_ok ──────┼── opening_ok ──┬── opening_sound
    vCalc_ok, finalCom_ok ───────┤                │
    walk_ok, dual_eval ──────────┘                ├── opening_complete
    groups_err, walk_err ─────────────────────────┘

## Main definitions
* `V6Hyp`: the hypotheses, all from the statements that use it and from the parts before.

## Main statements
* `opening_sound`: **if the typed opening has a value, the run of the Reference succeeds with it**,
  and no byte is left.
* `opening_complete`: **if the run of the Reference succeeds, the typed opening has its value.**

## Proof strategy
Both rest on `V6Hyp.opening_ok`: if the quotient at `x3` can be computed, the run succeeds. If it
cannot, the Reference fails too: in the grouping when two points of a set are equal (this happens at
the challenge `x = 0` only), else in the inversion (`x3` is an opening point).

## Assumptions
`V6Hyp`. None of the exclusions A1, A2, A3 enters.

## Not covered
The code of the contract (`opening_refines`, `Stages/Opening/Section.lean`), and that the queries of
the Reference are the plan's (`linearize_ok`, `Stages/QuotientV/Linearize.lean`).

## References
Rust `proofs/src/poly/kzg/mod.rs:321-574` (`multi_prepare`), `proofs/src/poly/kzg/utils.rs:37-133`;
`Midfall/Proofs/Algebra/Stages/Opening.lean` (`openingT`), `Stages/OpeningGroups.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Gen (Plan QuotientSizes)

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The two evaluations of the `DualMSM`.** From `eval_final` (`OpeningMsm.lean`). -/
theorem dual_eval {C : MSMKZG (Fr r) G₁} (hC : C.Wf) (x3 v : Fr r) (pi : G₁) :
    (dualOf (G₂ := G₂) (Gₜ := Gₜ) C x3 v pi).left.eval = pi ∧
    (dualOf (G₂ := G₂) (Gₜ := Gₜ) C x3 v pi).right.eval =
      C.eval * (gsmul v (P.g₁ : G₁))⁻¹ * gsmul x3 pi :=
  ⟨rfl, eval_final hC x3 v pi P.g₁ _ _⟩

/-- **The hypotheses of the comparison of the opening** (group V6 of docs/STAGES.md), all from the
    statements that use it (`Midfall/Statements.lean`) and from the stages before: the plan, its
    key, the Rust constants, no dummy queries, the laws of the codec; the first half of the run
    (`transcript_total`, `lagrange_values`); the queries (`linearize_ok`). -/
structure V6Hyp (E : VerifierEnv r G₁ G₂ Gₜ) (H : Halo2.Hash) (I : GenInput) (z : QuotientSizes)
    (p : Plan) (vk : VerifyingKey (Fr r) G₁) (inst : Array (Fr r)) (rd : Reads (Fr r) G₁)
    (q : Quot (Fr r)) (lin : Fr r × Fr r) (tr : VerifierTrace (Fr r) G₁)
    (alg : Verifier.AlgebraRead (Fr r) G₁) (t₁ : Transcript)
    (qs : Array (VerifierQuery (Fr r) G₁)) : Prop where
  /-- The planner accepts the input. -/
  plan : Plan.of I z = .ok p
  /-- The raw key is `vk` (`Decodes.key`). -/
  key : I.vk = vk.mapG E.g1.toEip
  /-- Rust's constants. -/
  rust : RustConstants E
  /-- The laws of the point codec. -/
  codec : G1CodecLaws E.g1
  /-- No dummy queries. -/
  dummy : E.dummyQueries = false
  /-- The first half of the Reference's run agrees with the typed values. -/
  first : FirstHalf E H (Features.of I.render) p vk inst rd tr alg t₁
  /-- The Reference's opening queries are the plan's, with the typed values. -/
  queries : QueriesMatch p vk rd q lin qs

variable {E : VerifierEnv r G₁ G₂ Gₜ} {H : Halo2.Hash} {I : GenInput} {z : QuotientSizes} {p : Plan}
  {vk : VerifyingKey (Fr r) G₁} {inst : Array (Fr r)} {rd : Reads (Fr r) G₁} {q : Quot (Fr r)}
  {lin : Fr r × Fr r} {tr : VerifierTrace (Fr r) G₁} {alg : Verifier.AlgebraRead (Fr r) G₁}
  {t₁ : Transcript} {qs : Array (VerifierQuery (Fr r) G₁)}

/-- The feature is the plan's. -/
theorem V6Hyp.cut (h : V6Hyp E H I z p vk inst rd q lin tr alg t₁ qs) :
    (Features.of I.render).truncatedChallenges = cutT p := by
  unfold cutT
  rw [plan_input h.plan]
  rfl

/-- If the points of each set are distinct, the grouping and `buildQ` succeed with the plan's
    values. -/
theorem V6Hyp.built (h : V6Hyp E H I z p vk inst rd q lin tr alg t₁ qs)
    (hx : ∀ S ∈ p.sets, (S.rots.map (rotPoint vk rd.x)).Nodup) :
    ∃ cm ps qc, constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs = .ok (cm, ps) ∧
      MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) (Features.of I.render) frFc rd.x1 cm ps =
        .ok (qc, setEvalsT p rd q, setPointsT p vk rd.x) ∧
      (∀ m ∈ qc, m.Wf) ∧ qc.toList.map MSMKZG.eval = p.sets.map (setComT p vk rd q lin) := by
  obtain ⟨cm, ps, h1, hG⟩ := groups_ok (G₂ := G₂) (Gₜ := Gₜ) h.plan h.key h.queries hx
  obtain ⟨qc, h2, hw, he⟩ := buildQ_ok (G₂ := G₂) (Gₜ := Gₜ) hG _ h.cut (sets_nonempty h.plan)
  exact ⟨cm, ps, qc, h1, h2, hw, he⟩

/-- **When `f_eval` succeeds, the run succeeds with the points of `openingT`.** -/
theorem V6Hyp.opening_ok (h : V6Hyp E H I z p vk inst rd q lin tr alg t₁ qs) {fe : Fr r}
    (hfe : fEvalT p vk rd q = .ok fe) :
    ∃ (g : DualMSM (Fr r) G₁ G₂ Gₜ) (t₂ : Transcript),
      openRun E (Features.of I.render) qs t₁ = .ok (g, t₂) ∧ t₂.assertEmpty = .ok () ∧
        (⟨g.left.eval, g.right.eval⟩ : PairIn G₁) = pairT p vk P.g₁ rd q lin fe := by
  have hl : rd.qEvals.length = p.sets.length := h.first.qEvalsLength
  -- `f_eval` succeeds, so every set is good, so its points are distinct
  have hs : (openingT p vk (P.g₁ : G₁) rd q lin).isSome := by
    unfold openingT; rw [hfe]; rfl
  have hgood := (openingT_isSome_iff p vk (P.g₁ : G₁) rd q lin
    (fun S hS => (sets_nonempty h.plan S hS).1) hl).mp hs
  have hx : ∀ S ∈ p.sets, (S.rots.map (rotPoint vk rd.x)).Nodup := by
    intro S hS
    rw [List.nodup_iff_injective_get]
    intro a b hab
    by_contra hne
    have ha : a.1 < S.rots.length := by simpa using a.2
    have hb : b.1 < S.rots.length := by simpa using b.2
    refine (hgood S hS).2 a.1 ha b.1 hb (fun e => hne (Fin.ext e)) ?_
    simpa [List.getD_eq_getElem?_getD, ha, hb] using hab
  obtain ⟨cm, ps, qc, h1, h2, hw, he⟩ := h.built hx
  obtain ⟨C, h4, hC, hCe⟩ := finalCom_ok (Features.of I.render) h.cut hw he
  have h5 := vCalc_ok (p := p) (rd := rd) (Features.of I.render) h.cut hl fe
  obtain ⟨t₂, hrun, hemp⟩ := walk_ok h.first h.rust h.codec h.dummy h1 h2 (by simp [setEvalsT])
    hfe h4 h5
  obtain ⟨el, er⟩ := dual_eval (G₂ := G₂) (Gₜ := Gₜ) hC rd.x3 (vT p rd fe)
    (rd.ptNamed p.protocol .pi)
  refine ⟨_, t₂, hrun, hemp, ?_⟩
  rw [el, er, hCe]
  rfl

/-- **The opening agrees, from the contract to the Reference.** If the typed opening has the value
    `k`, the Reference's run from the state `t₁` succeeds with a `DualMSM` whose two evaluations are
    `k.lhs` and `k.rhs`, and no byte is left. -/
theorem opening_sound (h : V6Hyp E H I z p vk inst rd q lin tr alg t₁ qs) {k : PairIn G₁}
    (hk : openingT p vk (P.g₁ : G₁) rd q lin = some k) :
    ∃ (g : DualMSM (Fr r) G₁ G₂ Gₜ) (t₂ : Transcript),
      openRun E (Features.of I.render) qs t₁ = .ok (g, t₂) ∧ g.left.eval = k.lhs ∧
        g.right.eval = k.rhs ∧ t₂.assertEmpty = .ok () := by
  obtain ⟨fe, hfe, rfl⟩ := (openingT_eq_some p vk (P.g₁ : G₁) rd q lin).mp hk
  obtain ⟨g, t₂, hrun, hemp, hv⟩ := h.opening_ok hfe
  exact ⟨g, t₂, hrun, congrArg PairIn.lhs hv, congrArg PairIn.rhs hv, hemp⟩

/-- **The opening agrees, from the Reference to the contract.** If the Reference's run succeeds, the
    typed opening is its two evaluations. That no byte is left is not needed as a hypothesis. -/
theorem opening_complete (h : V6Hyp E H I z p vk inst rd q lin tr alg t₁ qs)
    {g : DualMSM (Fr r) G₁ G₂ Gₜ} {t₂ : Transcript}
    (hrun : openRun E (Features.of I.render) qs t₁ = .ok (g, t₂)) :
    openingT p vk (P.g₁ : G₁) rd q lin = some ⟨g.left.eval, g.right.eval⟩ := by
  cases hfe : fEvalT p vk rd q with
  | ok fe =>
      obtain ⟨g', t₂', hrun', -, hv⟩ := h.opening_ok hfe
      rw [hrun] at hrun'
      cases hrun'
      exact (openingT_eq_some p vk (P.g₁ : G₁) rd q lin).mpr ⟨fe, hfe, hv.symm⟩
  | error e =>
      exfalso
      have herr : ∃ e, openRun E (Features.of I.render) qs t₁ = .error e := by
        refine walk_err h.first h.rust h.codec h.dummy ?_
        by_cases hx : ∀ S ∈ p.sets, (S.rots.map (rotPoint vk rd.x)).Nodup
        · obtain ⟨cm, ps, qc, h1, h2, -, -⟩ := h.built hx
          exact .inr ⟨cm, ps, qc, _, _, e, h1, h2, by simp [setEvalsT], hfe⟩
        · refine .inl (groups_err (G₂ := G₂) (Gₜ := Gₜ) h.plan h.key h.queries ?_)
          simpa using hx
      obtain ⟨e', he'⟩ := herr
      rw [hrun] at he'
      cases he'

end

end Midfall.Proofs.Algebra.Stages
