import Midfall.Proofs.Algebra.Stages.Compare
import Midfall.Proofs.Algebra.Stages.Split
import Midfall.Spec.ZeroSafeEvents

/-!
# Midfall.Proofs.Algebra.Stages.ZeroSafe: part 2 against the zero-safe verifier

## Purpose
The typed program of a contract multiplies the partial products of a lookup out. So does the
zero-safe verifier (`Midfall/Reference/ZeroSafe.lean`), and the Rust verifier divides them out. This
file compares the typed program with the zero-safe verifier. The comparison is the one of
`Split.lean` and `Compare.lean`, and the event A1 is not in it: there is no step at which the
zero-safe run fails and the typed program goes on.
Layer: algebra (SPEC §10), part 2.

## Main definitions
* `ZeroSafeLinearizes`: the one new fact about the stages: the zero-safe linearization succeeds,
  with the queries that the typed values predict.

## Main statements
* `zeroSafe_main_sound`, `zeroSafe_main_complete`: the typed `main` gives the two points of the
  zero-safe run, and conversely unless the challenge is in the domain.
* `zeroSafe_sound`: **an accepted typed run is a calldata that the zero-safe verifier accepts, or is
  in the zero-safe event A3.** No A1.
* `zeroSafe_complete`: the converse, unless the call is in the zero-safe event A2.

## Proof strategy
The transcript, the Lagrange values and the opening argument are the same functions in the two
verifiers, so their comparisons are read off the record that `gen_algebra` already uses
(`StageAgrees`), and the accumulator's off `Agrees`. Only the linearization is new. The rest follows
`main_sound_of_stages` and `part2Sound_of_agrees` line by line, and then goes from messages to the
calldata with `schedWireVia_schedule` and `readMsgsVia_scheduled`.

## Assumptions
None: the comparisons are hypotheses here. `gen_zeroSafeAlgebra`
(`Midfall/Proofs/Algebra/ZeroSafe.lean`) proves them for the certified generator.

## References
`Midfall/Spec/ZeroSafeEvents.lean` (the events); docs/STAGES.md §4.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Reference.Schedule
open Midfall.Proofs (bind_ok)
open Midfall.Proofs.ZeroSafe (linearizeAtVia)

section
variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The zero-safe linearization succeeds, with the predicted queries**: the fields `linearize_ok`
    and `linearize_err` of `StageAgrees` for the zero-safe verifier, in one, because it does not
    fail. `linearize_zeroSafe` (`Stages/QuotientV/Linearize.lean`) proves it for a planned key. -/
def ZeroSafeLinearizes (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (S : StageFns (Fr p) G₁)
    (M1 : Array (Fr p) → Reads (Fr p) G₁ → VerifierTrace (Fr p) G₁ →
      Verifier.AlgebraRead (Fr p) G₁ → Transcript → Prop)
    (M2 : Reads (Fr p) G₁ → Lagr (Fr p) → Array (VerifierQuery (Fr p) G₁) → Prop) : Prop :=
  ∀ inst rd tr alg t₁ lg, M1 inst rd tr alg t₁ → S.lagrange inst rd = some lg →
    ∃ qs, linearizeAtVia zeroSafePartials E F vk inst tr alg = .ok qs ∧ M2 rd lg qs

variable {E : VerifierEnv p G₁ G₂ Gₜ} {H : Hash} {F : Features} {vk : VerifyingKey (Fr p) G₁}
  {params : ParamsVerifierKZG G₁ G₂} {acc : Option AccumulatorEncoding}
  {ni : Nat} {K : List WireSlot} {S : StageFns (Fr p) G₁}
  {M1 : Array (Fr p) → Reads (Fr p) G₁ → VerifierTrace (Fr p) G₁ →
    Verifier.AlgebraRead (Fr p) G₁ → Transcript → Prop}
  {M2 : Reads (Fr p) G₁ → Lagr (Fr p) → Array (VerifierQuery (Fr p) G₁) → Prop}

/-- **If the typed `main` gives two points, the zero-safe run gives the same two.** No exception:
    `main_sound_of_stages` has the event A1 as a second case. -/
theorem zeroSafe_main_sound (h : StageAgrees E H F vk ni K S M1 M2)
    (hz : ZeroSafeLinearizes E F vk S M1 M2) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (k : PairIn G₁) (hn : inst.size = ni)
    (hk : ms.map Msg.slot = K) (hm : S.program.main inst ms = some k) :
    ∃ g, prepareMsgsVia (Gₜ := Gₜ) zeroSafePartials E H F vk inst ms = .ok g ∧
      g.left.eval = k.lhs ∧ g.right.eval = k.rhs := by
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
      obtain ⟨qs, hq, h2⟩ := hz inst rd tr alg t₁ lg h1 hl
      obtain ⟨g, t₂, ho, he, hL, hR⟩ := h.opening_sound inst rd tr alg t₁ lg qs k h1 h2 hm
      exact ⟨g, (prepareMsgsVia_ok_iff _ E H F vk inst ms g).mpr ⟨tr, alg, t₁, qs, t₂, hrun, hq,
        ho, he⟩, hL, hR⟩

/-- **If the zero-safe run gives its two points, the typed `main` gives the same two**, or the
    evaluation challenge is in the domain. As `main_complete_of_stages`. -/
theorem zeroSafe_main_complete (h : StageAgrees E H F vk ni K S M1 M2)
    (hz : ZeroSafeLinearizes E F vk S M1 M2) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (g : DualMSM (Fr p) G₁ G₂ Gₜ) (hn : inst.size = ni)
    (hk : ms.map Msg.slot = K)
    (hg : prepareMsgsVia (Gₜ := Gₜ) zeroSafePartials E H F vk inst ms = .ok g) :
    S.program.main inst ms = some ⟨g.left.eval, g.right.eval⟩ ∨ A2Msgs E H F vk inst ms := by
  obtain ⟨tr, alg, t₁, qs, t₂, hrun, hq, ho, -⟩ :=
    (prepareMsgsVia_ok_iff _ E H F vk inst ms g).mp hg
  obtain ⟨rd, ht⟩ := h.transcript_total inst ms hn hk
  have h1 := h.mirror inst ms rd tr alg t₁ hn hk ht hrun
  cases hl : S.lagrange inst rd with
  | none =>
    right
    exact ⟨alg.x, by simp [evalChallenge, hrun], (h.lagrange_none inst rd tr alg t₁ h1).mp hl⟩
  | some lg =>
    left
    obtain ⟨qs', hq', h2⟩ := hz inst rd tr alg t₁ lg h1 hl
    rw [hq] at hq'
    cases hq'
    simp only [StageFns.program, ht, hl, Option.bind_some]
    exact h.opening_complete inst rd tr alg t₁ lg qs g t₂ h1 h2 ho

/-- **The verdict on the bytes of a message list**: the run on the messages, and the check of its
    two points. The run on bytes and the run on messages are the same program (`prepareMsgsVia`
    writes the messages first), for every way to compute the partial products. -/
theorem verifyVia_msgsWire_ok_iff (cp : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    verifyVia (Gₜ := Gₜ) cp E H F params vk inst (msgsWire E ms) = .ok () ↔
      ∃ g, prepareMsgsVia (Gₜ := Gₜ) cp E H F vk inst ms = .ok g ∧
        rustPairingCheck params g.left.eval g.right.eval := by
  unfold verifyVia prepareMsgsVia
  cases (prepareVia (Gₜ := Gₜ) cp E F vk inst).run (Transcript.initWithHash H (msgsWire E ms)) with
  | error e =>
      constructor
      · intro h; cases h
      · rintro ⟨g, h, -⟩; cases h
  | ok v =>
    obtain ⟨g, t⟩ := v
    simp only [bind, Except.bind]
    cases t.assertEmpty with
    | error e =>
      constructor
      · intro h; cases h
      · rintro ⟨g, h, -⟩; cases h
    | ok u =>
      simp only [← dualMSM_check_iff]
      constructor
      · intro h
        refine ⟨g, rfl, ?_⟩
        cases hb : DualMSM.check g params with
        | true => rfl
        | false => rw [hb] at h; cases h
      · rintro ⟨g', h, hb⟩
        cases h
        rw [hb]
        rfl

/-- **Soundness against the zero-safe verifier, for one call.**

    In words: let the typed program accept public inputs and messages of the scheduled kinds. Then
    the zero-safe verifier accepts their calldata, or the call is in the zero-safe event A3: the two
    pairing checks do not both hold and the one batched check does.

    * Hypotheses: the stages agree with the Rust run (`hS`), the zero-safe linearization succeeds
      with the predicted queries (`hz`), the accumulator agrees (`hA`), and messages of the
      scheduled kinds are read back from their bytes (`hw`, `schedWireVia_schedule`).
    * Not in it: a case A1. `algebra_call` needs one for the Rust verifier.
    * Used by `gen_zeroSafeAlgebra` (`Midfall/Proofs/Algebra/ZeroSafe.lean`). -/
theorem zeroSafe_sound (hS : StageAgrees E H F vk ni K S M1 M2)
    (hz : ZeroSafeLinearizes E F vk S M1 M2) (hA : Agrees E H F params vk ni acc K S.program)
    (hw : SchedWireVia (Gₜ := Gₜ) zeroSafePartials E H F vk K)
    {inst : Array (Fr p)} {ms : List (Msg (Fr p) G₁)} (hn : inst.size = ni)
    (hk : ms.map Msg.slot = K) (ht : S.program.Tacc H E.g1 params inst ms) :
    ZeroSafe.Accepts E H F params vk ni acc (calldataOf E.g1 ms (inst.toList.map frWord)) ∨
      AccPairingCancelsVia zeroSafePartials E H F params vk ni acc
        (calldataOf E.g1 ms (inst.toList.map frWord)) := by
  obtain ⟨a, k, ha, hm, hchk⟩ := ht
  obtain ⟨g, hg, hl, hr⟩ := zeroSafe_main_sound hS hz inst ms k hn hk hm
  have hread := hw inst ms g hk hg
  -- Rust's two checks give the verdict on the messages' bytes.
  have hacc : rustPairingCheck params k.lhs k.rhs → accumulatorOk E params vk acc inst →
      ZeroSafe.Accepts E H F params vk ni acc (calldataOf E.g1 ms (inst.toList.map frWord)) :=
    fun hK hO => ⟨msgsWire E ms, inst, hn,
      (verifyVia_msgsWire_ok_iff _ E H F params vk inst ms).mpr ⟨g, hg, by rw [hl, hr]; exact hK⟩,
      by unfold repackVia; rw [hread]; rfl, hO⟩
  cases acc with
  | none =>
      have := hA.acc_none rfl inst hn
      rw [ha] at this
      cases this
      exact .inl (hacc hchk trivial)
  | some enc =>
      obtain ⟨A, hAr, rfl⟩ := (hA.acc_some enc rfl inst a hn).mp ha
      by_cases hboth : rustPairingCheck params k.lhs k.rhs ∧
          rustPairingCheck params (A.lhs.eval (selfVkFixedBases (P := P) vk))
            (A.rhs.eval (selfVkFixedBases (P := P) vk))
      · exact .inl (hacc hboth.1 ⟨A, hAr, (hA.acc_check enc rfl inst A hn hAr).mpr hboth.2⟩)
      · refine .inr ⟨msgsWire E ms, inst, ms, ⟨hn, hread, rfl⟩, ?_⟩
        simp only [PairingCancelsOnVia, hg, hAr, hl, hr]
        exact ⟨hchk, hboth⟩

/-- **Completeness against the zero-safe verifier, for one call.**

    In words: let the zero-safe verifier accept the calldata `cd`. Then `cd` is the calldata of
    public inputs and messages of the scheduled kinds that the typed program accepts, or the call is
    in the zero-safe event A2: the evaluation challenge is in the domain.

    Hypotheses: those of `zeroSafe_sound`, with `hr` in the place of `hw`: a complete read has the
    scheduled kinds and encodes back to the proof (`readMsgsVia_scheduled`). -/
theorem zeroSafe_complete (hS : StageAgrees E H F vk ni K S M1 M2)
    (hz : ZeroSafeLinearizes E F vk S M1 M2) (hA : Agrees E H F params vk ni acc K S.program)
    (hr : ∀ (inst : Array (Fr p)) (π : Bytes) (ms : List (Msg (Fr p) G₁)),
      readMsgsVia (Gₜ := Gₜ) zeroSafePartials E H F vk inst π = some ms →
      ms.map Msg.slot = K ∧ msgsWire E ms = π)
    {cd : Bytes} (h : ZeroSafe.Accepts E H F params vk ni acc cd) :
    (∃ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)), inst.size = ni ∧ ms.map Msg.slot = K ∧
        cd = calldataOf E.g1 ms (inst.toList.map frWord) ∧ S.program.Tacc H E.g1 params inst ms) ∨
      EvalChallengeInDomainVia zeroSafePartials E H F params vk ni acc cd := by
  obtain ⟨π, inst, hn, hv, hcd, hO⟩ := h
  obtain ⟨ms, hread, rfl⟩ := Option.map_eq_some_iff.mp hcd
  obtain ⟨hk, rfl⟩ := hr inst π ms hread
  obtain ⟨g, hg, hK⟩ := (verifyVia_msgsWire_ok_iff _ E H F params vk inst ms).mp hv
  rcases zeroSafe_main_complete hS hz inst ms g hn hk hg with hm | h2
  · refine .inl ⟨inst, ms, hn, hk, rfl, ?_⟩
    cases acc with
    | none => exact ⟨none, _, hA.acc_none rfl inst hn, hm, hK⟩
    | some enc =>
        obtain ⟨A, hAr, hAc⟩ := hO
        have hAp := (hA.acc_check enc rfl inst A hn hAr).mp hAc
        exact ⟨_, _, (hA.acc_some enc rfl inst _ hn).mpr ⟨A, hAr, rfl⟩, hm,
          batchedPairingCheck_of_both params _ _ _ _ _ hK hAp⟩
  · exact .inr ⟨msgsWire E ms, inst, ms, ⟨hn, hread, rfl⟩, hv, hO, h2⟩

end

end Midfall.Proofs.Algebra.Stages
