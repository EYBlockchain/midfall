import Midfall.Proofs.Algebra.Stages.Chain

/-!
# Midfall.Proofs.Algebra.Stages.Split: the comparison of `main`, from the stages

## Purpose
The Rust run on messages is three steps: the first half up to the evaluations
(`runUpToAlgebra`), the linearization (`linearizeAt`), and the opening argument
(`multiPrepare`). This file states how each typed stage agrees with its step (`StageAgrees`), and
proves that this gives the two `main` fields of `Agrees`.
Layer: algebra (SPEC §10), part 2.

## Main definitions
* `StageAgrees`: the comparisons V1 (transcript), V2 (Lagrange), V4 and V5 (linearization,
  quotient) and V6 (opening), for two relations `M1` (after the first half) and `M2` (after the
  linearization). Here they are parameters; the comparisons use `FirstHalf` and `QueriesMatch`.

## Main statements
* `prepareMsgsVia_ok_iff`, `prepareMsgs_ok_iff`: the run on messages succeeds exactly when its three
  steps do; for any way to compute the partial products of a lookup, and for the Rust verifier.
* `main_sound_of_stages`, `main_complete_of_stages`: the two `main` fields of `Agrees`.

## Proof strategy
`prepareMsgsVia_ok_iff` unfolds the run, which is defined as its two halves. The two compositions
then follow the three steps. The events: A2 is "the first half succeeds and `x^n = 1`", which is
where the typed Lagrange stage is `none`; A1 is "the linearization panics at the lookup inversion",
the only failure `StageAgrees.linearize_err` allows.

## Assumptions
None.

## Not covered
`StageAgrees` for the program of a plan: `stageAgrees_of` (`Stages/Glue/Agrees.lean`).

## References
docs/STAGES.md §4; `Midfall/Spec/Exclusions.lean` §1 (`prepare_split`, `runUpToAlgebra`,
`linearizeAt`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering

section
variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- The opening argument as the Rust run calls it. -/
abbrev openRun (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (qs : Array (VerifierQuery (Fr p) G₁)) (t₁ : Transcript) :
    Except Fault (DualMSM (Fr p) G₁ G₂ Gₜ × Transcript) :=
  ((Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries).multiPrepare qs).run t₁

/-- **The run on messages succeeds exactly when its three steps do** and no byte is left, whatever
    way `cp` the partial products of a lookup are computed (`Midfall/Reference/ZeroSafe.lean`).
    Used by `prepareMsgs_ok_iff`, for the Rust verifier, and for the zero-safe one in
    `Stages/ZeroSafe.lean`. -/
theorem prepareMsgsVia_ok_iff (cp : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (g : DualMSM (Fr p) G₁ G₂ Gₜ) :
    prepareMsgsVia (Gₜ := Gₜ) cp E H F vk inst ms = .ok g ↔
      ∃ tr alg t₁ qs t₂, runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁) ∧
        ZeroSafe.linearizeAtVia cp E F vk inst tr alg = .ok qs ∧
        openRun E F qs t₁ = .ok (g, t₂) ∧ t₂.assertEmpty = .ok () := by
  unfold prepareMsgsVia prepareVia
  simp only [StateT.run_bind]
  unfold runUpToAlgebra ZeroSafe.linearizeAtVia openRun
  cases (prepareUpToAlgebra E.g1 F vk solCommitted (solInstances inst)).run
      (Transcript.initWithHash H (msgsWire E ms)) with
  | error e => simp [bind, Except.bind]
  | ok v =>
    obtain ⟨⟨tr, alg⟩, t₁⟩ := v
    unfold prepareFromAlgebraVia
    obtain ⟨L, hL⟩ : ∃ L, linearizeVia cp E.delta vk tr.adviceCommitments
        (if F.committedInstances = true then solCommitted
          else arrayReplicate (solInstances inst).size #[]) tr.y tr.beta tr.gamma tr.theta
        tr.trashChallenge tr.challenges alg = L := ⟨_, rfl⟩
    simp only [bind, Except.bind, StateT.run, hL]
    cases L with
    | error e => simp [StateT.bind, StateT.lift, bind, Except.bind, hL]
    | ok qs =>
      cases hm : (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F
          E.dummyQueries).multiPrepare qs t₁ with
      | error e =>
        cases e <;> simp [StateT.bind, StateT.lift, StateT.get, bind, Except.bind, pure,
          Except.pure, hm, hL, throw, throwThe, MonadExceptOf.throw]
      | ok v =>
        obtain ⟨g', t₂⟩ := v
        simp only [StateT.bind, StateT.lift, StateT.get, StateT.set, bind, Except.bind, pure,
          Except.pure, StateT.pure, hm, Except.ok.injEq, Prod.mk.injEq]
        cases ha : t₂.assertEmpty with
        | error e => simp [ha, hL, hm]
        | ok u =>
          simp only [Except.ok.injEq]
          constructor
          · rintro rfl
            exact ⟨tr, alg, t₁, qs, t₂, ⟨⟨rfl, rfl⟩, rfl⟩, hL, hm, ha⟩
          · rintro ⟨_, _, _, qs', t₂', ⟨⟨rfl, rfl⟩, rfl⟩, h1, h2, -⟩
            rw [hL] at h1
            cases h1
            rw [hm] at h2
            cases h2
            rfl

/-- **The Rust run on messages succeeds exactly when its three steps do** and no byte is left. -/
theorem prepareMsgs_ok_iff (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (g : DualMSM (Fr p) G₁ G₂ Gₜ) :
    prepareMsgs (Gₜ := Gₜ) E H F vk inst ms = .ok g ↔
      ∃ tr alg t₁ qs t₂, runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁) ∧
        linearizeAt E F vk inst tr alg = .ok qs ∧
        openRun E F qs t₁ = .ok (g, t₂) ∧ t₂.assertEmpty = .ok () := by
  rw [← ZeroSafe.prepareMsgsVia_rust, ← ZeroSafe.linearizeAtVia_rust]
  exact prepareMsgsVia_ok_iff rustPartials E H F vk inst ms g

/-- **The stages agree with the steps of the Rust run** (V1, V2, V4, V5, V6), on `ni`
    public inputs and messages of kinds `K`. `M1` relates the typed reads to the result of the
    first half; `M2` relates the typed values to the opening queries. -/
structure StageAgrees (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (ni : Nat) (K : List WireSlot) (S : StageFns (Fr p) G₁)
    (M1 : Array (Fr p) → Reads (Fr p) G₁ → VerifierTrace (Fr p) G₁ →
      Verifier.AlgebraRead (Fr p) G₁ → Transcript → Prop)
    (M2 : Reads (Fr p) G₁ → Lagr (Fr p) → Array (VerifierQuery (Fr p) G₁) → Prop) : Prop where
  /-- V1: on messages of the scheduled kinds the typed transcript does not fail. -/
  transcript_total : ∀ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)), inst.size = ni →
    ms.map Msg.slot = K → ∃ rd, S.transcript inst ms = some rd
  /-- V1: on such messages the first half of the Rust run succeeds. -/
  run_ok : ∀ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)), inst.size = ni →
    ms.map Msg.slot = K → ∃ v, runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok v
  /-- V1: the typed reads are what the first half read. -/
  mirror : ∀ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) rd tr alg t₁, inst.size = ni →
    ms.map Msg.slot = K → S.transcript inst ms = some rd →
    runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁) → M1 inst rd tr alg t₁
  /-- V2: the Lagrange stage rejects exactly when the challenge is in the domain. The only
      place of A2. -/
  lagrange_none : ∀ inst rd tr alg t₁, M1 inst rd tr alg t₁ →
    (S.lagrange inst rd = none ↔ alg.x ^ vk.n = 1)
  /-- V4, V5: a successful linearization gives the queries the plan predicts. -/
  linearize_ok : ∀ inst rd tr alg t₁ lg qs, M1 inst rd tr alg t₁ → S.lagrange inst rd = some lg →
    linearizeAt E F vk inst tr alg = .ok qs → M2 rd lg qs
  /-- V4: the linearization fails only by a panic, that of a lookup's inversion. The only place of
      A1. -/
  linearize_err : ∀ inst rd tr alg t₁ lg e, M1 inst rd tr alg t₁ →
    S.lagrange inst rd = some lg → linearizeAt E F vk inst tr alg = .error e →
    ∃ site, e = Fault.panic site
  /-- V6: if the typed opening succeeds, the Rust opening does, with the same two points, and
      no byte is left. -/
  opening_sound : ∀ inst rd tr alg t₁ lg qs k, M1 inst rd tr alg t₁ → M2 rd lg qs →
    S.opening rd (S.quotient rd lg) (S.lin rd) = some k →
    ∃ g t₂, openRun E F qs t₁ = .ok (g, t₂) ∧ t₂.assertEmpty = .ok () ∧
      g.left.eval = k.lhs ∧ g.right.eval = k.rhs
  /-- V6: if the Rust opening succeeds, the typed opening computes its two points. -/
  opening_complete : ∀ inst rd tr alg t₁ lg qs g t₂, M1 inst rd tr alg t₁ → M2 rd lg qs →
    openRun E F qs t₁ = .ok (g, t₂) →
    S.opening rd (S.quotient rd lg) (S.lin rd) = some ⟨g.left.eval, g.right.eval⟩

variable {E : VerifierEnv p G₁ G₂ Gₜ} {H : Hash} {F : Features} {vk : VerifyingKey (Fr p) G₁}
  {ni : Nat} {K : List WireSlot} {S : StageFns (Fr p) G₁}
  {M1 : Array (Fr p) → Reads (Fr p) G₁ → VerifierTrace (Fr p) G₁ →
    Verifier.AlgebraRead (Fr p) G₁ → Transcript → Prop}
  {M2 : Reads (Fr p) G₁ → Lagr (Fr p) → Array (VerifierQuery (Fr p) G₁) → Prop}

/-- **`Agrees.main_sound` from the stages.**

    In words: if the typed `main` gives two points, the Rust run on the same messages gives the
    same two, or its linearization panics at the lookup inversion (A1). -/
theorem main_sound_of_stages (h : StageAgrees E H F vk ni K S M1 M2) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (k : PairIn G₁) (hn : inst.size = ni)
    (hk : ms.map Msg.slot = K) (hm : S.program.main inst ms = some k) :
    (∃ g, prepareMsgs (Gₜ := Gₜ) E H F vk inst ms = .ok g ∧
      g.left.eval = k.lhs ∧ g.right.eval = k.rhs) ∨ A1Msgs E H F vk inst ms := by
  obtain ⟨⟨⟨tr, alg⟩, t₁⟩, hrun⟩ := h.run_ok inst ms hn hk
  simp only [StageFns.program] at hm
  cases ht : S.transcript inst ms with
  | none => simp [ht] at hm
  | some rd =>
    have h1 := h.mirror inst ms rd tr alg t₁ hn hk ht hrun
    cases hl : S.lagrange inst rd with
    | none => simp [ht, hl] at hm
    | some lg =>
      simp only [ht, hl, Option.bind_some] at hm
      cases hq : linearizeAt E F vk inst tr alg with
      | error e =>
        right
        obtain ⟨site, rfl⟩ := h.linearize_err inst rd tr alg t₁ lg e h1 hl hq
        exact ⟨tr, alg, t₁, hrun, site, hq⟩
      | ok qs =>
        left
        obtain ⟨g, t₂, ho, he, hL, hR⟩ := h.opening_sound inst rd tr alg t₁ lg qs k h1
          (h.linearize_ok inst rd tr alg t₁ lg qs h1 hl hq) hm
        exact ⟨g, (prepareMsgs_ok_iff E H F vk inst ms g).mpr ⟨tr, alg, t₁, qs, t₂, hrun, hq,
          ho, he⟩, hL, hR⟩

/-- **`Agrees.main_complete` from the stages.**

    In words: if the Rust run gives its two points, the typed `main` gives the same two, or the
    evaluation challenge is in the domain (A2). -/
theorem main_complete_of_stages (h : StageAgrees E H F vk ni K S M1 M2) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (g : DualMSM (Fr p) G₁ G₂ Gₜ) (hn : inst.size = ni)
    (hk : ms.map Msg.slot = K) (hg : prepareMsgs (Gₜ := Gₜ) E H F vk inst ms = .ok g) :
    S.program.main inst ms = some ⟨g.left.eval, g.right.eval⟩ ∨ A2Msgs E H F vk inst ms := by
  obtain ⟨tr, alg, t₁, qs, t₂, hrun, hq, ho, -⟩ := (prepareMsgs_ok_iff E H F vk inst ms g).mp hg
  obtain ⟨rd, ht⟩ := h.transcript_total inst ms hn hk
  have h1 := h.mirror inst ms rd tr alg t₁ hn hk ht hrun
  cases hl : S.lagrange inst rd with
  | none =>
    right
    exact ⟨alg.x, by simp [evalChallenge, hrun], (h.lagrange_none inst rd tr alg t₁ h1).mp hl⟩
  | some lg =>
    left
    simp only [StageFns.program, ht, hl, Option.bind_some]
    exact h.opening_complete inst rd tr alg t₁ lg qs g t₂ h1
      (h.linearize_ok inst rd tr alg t₁ lg qs h1 hl hq) ho

end

end Midfall.Proofs.Algebra.Stages
