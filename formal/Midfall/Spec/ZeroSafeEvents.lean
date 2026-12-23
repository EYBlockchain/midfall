import Midfall.Reference.ZeroSafe
import Midfall.Spec.Setting

/-!
# Midfall.Spec.ZeroSafeEvents: the events A2 and A3 on the run of the zero-safe verifier

## Purpose
`Midfall/Reference/ZeroSafe.lean` defines a verdict that differs from the Rust verifier's in one
line: it does not panic on a zero denominator of a lookup. A statement against that verdict needs no
exclusion A1. It still needs A3 (and, for the converse, A2), and those must be read on the run of
the same verifier: `Reference.AccPairingCancels` speaks of the final pairing input of the Rust run,
and where Rust panics there is none, so the event would be false there and exclude nothing. This
file has the events for the zero-safe run, and the names a statement uses for them on a `Setting`.

**Trusted: a reviewer must read this file.** Every definition is the text of one in
`Midfall/Spec/Exclusions.lean` with the run as a parameter. At Rust's line each is proved equal to
the original (`Midfall/Proofs/ZeroSafe/Ties.lean`: `carriesVia_rust`, `pairingCancelsOnVia_rust`,
`accPairingCancelsVia_rust`, `evalChallengeInDomainVia_rust`), so the kernel checks that nothing
else was changed. Layer: the statements (SPEC §3).

## Main definitions
* `Reference.CarriesVia`, `PairingCancelsOnVia`, `AccPairingCancelsVia`, `EvalChallengeInDomainVia`:
  the events of `Exclusions.lean`, with the partial products as a parameter.
* `Setting.ZeroSafeAccepts`: the zero-safe verifier accepts what a calldata carries.
* `Setting.ZeroSafeAccPairingCancels`, `Setting.ZeroSafeEvalChallengeInDomain`: A3 and A2 on its
  run.

There is no zero-safe A1. That is the point.

## Main statements
* `Setting.zeroSafeAccepts_of_evalChallengeInDomain`: A2 is about proofs that are accepted, so a
  soundness statement need not exclude it.

## Proof strategy
The one theorem repacks the conjuncts of the event as those of the verdict.

## Assumptions
None is made here.

## References
`Midfall/Spec/Exclusions.lean` (the three events, with the Rust and the contract's side of each);
`Midfall/Spec/Setting.lean`; docs/SPEC.md §2.5; docs/contract-improvements.md A1, A2, A3.
-/

set_option autoImplicit false

namespace Midfall.Reference

open Midfall Midfall.Halo2 Midfall.Lowering

section Events

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **`cd` carries the native proof `π`**, read by the run with `chunkPartials`: the text of
    `Carries`, with `readMsgsVia`. There are `ni` public inputs, the run reads `π` to its end as the
    messages `ms`, and `cd` is their calldata. -/
def CarriesVia (chunkPartials : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (ni : Nat) (cd π : Bytes) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) : Prop :=
  inst.size = ni ∧
    readMsgsVia (Gₜ := Gₜ) chunkPartials E H F vk inst π = some ms ∧
    cd = calldataOf E.g1 ms (inst.toList.map frWord)

/-- **The batched pairing cancels on `(inst, ms)`**: the text of `PairingCancelsOn`, with
    `prepareMsgsVia`. An accumulator is configured; the run ends with the pairing input `g`; the
    public inputs read as the accumulator `a`; the contract's one combined equation holds, and the
    two separate equations, of the proof and of the accumulator, do not both hold. -/
def PairingCancelsOnVia (chunkPartials : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (acc : Option AccumulatorEncoding) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) : Prop :=
  match acc with
  | none => False
  | some enc =>
      match prepareMsgsVia (Gₜ := Gₜ) chunkPartials E H F vk inst ms,
          readAcc (G₂ := G₂) (Gₜ := Gₜ) E.g1 vk enc inst with
      | .ok g, some a =>
          let fb := selfVkFixedBases (P := P) vk
          let KL := g.left.eval
          let KR := g.right.eval
          let AL := a.lhs.eval fb
          let AR := a.rhs.eval fb
          batchedPairingCheck params (batchAlpha H E.g1 KL KR AL AR) KL KR AL AR ∧
            ¬ (rustPairingCheck params KL KR ∧ rustPairingCheck params AL AR)
      | _, _ => False

/-- **A3 on the run with `chunkPartials`**: the text of `AccPairingCancels`. `cd` carries a proof on
    which the batched pairing cancels. -/
def AccPairingCancelsVia (chunkPartials : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (cd : Bytes) : Prop :=
  ∃ (π : Bytes) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
    CarriesVia (Gₜ := Gₜ) chunkPartials E H F vk ni cd π inst ms ∧
      PairingCancelsOnVia chunkPartials E H F params vk acc inst ms

/-- **A2 on the run with `chunkPartials`**: the text of `EvalChallengeInDomain`. The verifier
    accepts the proof that `cd` carries, and its evaluation challenge satisfies `x ^ n = 1`. The
    challenge is drawn in the first half of the run, which has no `chunkPartials`. -/
def EvalChallengeInDomainVia (chunkPartials : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ)
    (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (ni : Nat) (acc : Option AccumulatorEncoding) (cd : Bytes) : Prop :=
  ∃ (π : Bytes) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
    CarriesVia (Gₜ := Gₜ) chunkPartials E H F vk ni cd π inst ms ∧
    verifyVia (Gₜ := Gₜ) chunkPartials E H F params vk inst π = .ok () ∧
    accumulatorOk E params vk acc inst ∧
    ∃ x, evalChallenge E H F vk inst π = some x ∧ x ^ vk.n = 1

end Events

end Midfall.Reference

namespace Midfall.Spec.Setting
open Midfall.Halo2

variable (S : Setting) (H : Halo2.Hash) (I : GenInput) (cd : Bytes)

/-- **The zero-safe verifier accepts what the calldata `cd` carries**
    (`Reference.ZeroSafe.Accepts`): as `S.RustAccepts`, for the Rust verifier with the partial
    products of a lookup multiplied out instead of divided out (`logup.rs:460`). -/
def ZeroSafeAccepts : Prop :=
  Reference.ZeroSafe.Accepts S.E H (Features.of I.render) S.params S.vk I.ni I.config.accumulator cd

/-- **A3 on the zero-safe run**: the proof's pairing check and the accumulator's both fail, and the
    one batched check of the contract holds. As `S.AccPairingCancels`, which speaks of the Rust run
    and so is false of every proof on which Rust panics. -/
def ZeroSafeAccPairingCancels : Prop :=
  Reference.AccPairingCancelsVia Reference.zeroSafePartials S.E H (Features.of I.render) S.params
    S.vk I.ni I.config.accumulator cd

/-- **A2 on the zero-safe run**: the zero-safe verifier accepts, and the evaluation challenge
    satisfies `x ^ n = 1`. The contract rejects such a proof. -/
def ZeroSafeEvalChallengeInDomain : Prop :=
  Reference.EvalChallengeInDomainVia Reference.zeroSafePartials S.E H (Features.of I.render)
    S.params S.vk I.ni I.config.accumulator cd

variable {S H I cd}

/-- **In the zero-safe A2 the zero-safe verifier accepts.** So a contract that accepts there accepts
    nothing that this verifier rejects, and the soundness statement need not exclude it. No
    hypothesis. -/
theorem zeroSafeAccepts_of_evalChallengeInDomain (h : S.ZeroSafeEvalChallengeInDomain H I cd) :
    S.ZeroSafeAccepts H I cd := by
  obtain ⟨π, inst, ms, ⟨hn, hread, hcd⟩, hv, ha, -⟩ := h
  exact ⟨π, inst, hn, hv, by rw [Reference.repackVia, hread, Option.map_some, hcd], ha⟩

end Midfall.Spec.Setting
