import MidfallSecurity.Abstract.Run

/-!
# The run's challenges and reads are the chain's and the parse's (layer A, rows M1 and M0)

* What this file is: the two facts about the transcript walk that T1 needs beyond
  `challenge_eq` (`Abstract/Chain.lean`): the first half's records are made by name from typed
  reads whose evaluations and limbs are those of `Abs.parse` (`run_reads`), and the opening
  phases squeeze the chain's `x1` to `x4` and read the parse's `f_com`, `x3` evaluations and
  `pi` (`challenge_eq_open`).
* What it is for: the assembly of `verify_refines_abs` (`Abstract/Refinement`).
* Where it sits: imports `Abstract/Run`; used by `Abstract/Refinement`.
* Main declarations: `run_reads`, `challenge_eq_open`.
* How to read it: both follow the typed walk of the main package (`firstT`, `openT`,
  `parseTrace_follows'`, `readAlgebra_follows'`), which is generic in the field.
* What it does not do: anything about the values computed from the reads (the row lemmas).
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Proofs.Algebra.Stages

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **In words.** The first half's records on scheduled messages are made by name
    (`traceOf`, `algebraOf`) from typed reads `rd` of the plan's lengths, whose evaluations are
    the parsed proof's and whose limbs are the parsed limbs.
    **Hypotheses.** `EnvOk`, Core's `KeyShape`, the scheduled kinds, `inst.size < 2^31`.
    **Does not say** what the challenges are (`challenge_eq`).
    **Proof.** The typed walk `firstT` succeeds on scheduled messages; `parseTrace_follows'` and
    `readAlgebra_follows'` (as `first_follows`, `Stages/TranscriptV`, at generic `p`) give the
    records; the walk reads the messages in schedule order, so its evaluations are the parse's. -/
theorem run_reads (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (hE : EnvOk E F) (hk : KeyShape vk F) (hms : ms.map Msg.slot = schedule vk F)
    (hni : inst.size < 2 ^ 31)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript)
    (hrun : runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁)) :
    ∃ rd : Reads (Fr p) G₁,
      tr = traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd ∧
      alg = algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd ∧
      rd.pts.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).points.length ∧
      rd.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length ∧
      rd.evals = (Abs.parse vk F ms).evals ∧
      alg.quotientLimbComs.toList = (Abs.parse vk F ms).limbs := by
  sorry

/-- **M1 for the opening. In words.** On a successful run, the opening phases squeeze the chain's
    `x1`, `x2`, `x3` (cut as the feature says) and `x4`, and read the parsed `f_com`, evaluations
    at `x3` and `pi`.
    **Hypotheses.** As `run_reads`.
    **Does not say** anything about the first half (`challenge_eq`).
    **Proof.** `FirstHalf.resume`-style: the state after the first half is the chain state after
    the evaluation round; phase A squeezes twice, phase B reads one point, squeezes, reads one
    scalar per point set, phase C squeezes and reads one point; no byte is left, so the number of
    point sets read is the schedule's `pointSetCount`. -/
theorem challenge_eq_open (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (hE : EnvOk E F) (hk : KeyShape vk F)
    (hms : ms.map Msg.slot = schedule vk F) (hni : inst.size < 2 ^ 31)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (qs : Array (VerifierQuery (Fr p) G₁)) (a : MultiPrepare.PhaseA (Fr p) G₁)
    (b : MultiPrepare.PhaseB (Fr p) G₁) (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (hrun : Abs.RunOk E H F params vk inst ms tr alg qs a b c) :
    a.x1 = (Abs.challenges H E F vk inst ms).x1 ∧ a.x2 = (Abs.challenges H E F vk inst ms).x2 ∧
      b.x3 = (Abs.challenges H E F vk inst ms).x3 ∧ c.x4 = (Abs.challenges H E F vk inst ms).x4 ∧
      b.fCom = (Abs.parse vk F ms).fCom ∧ b.qEvalsOnX3 = (Abs.parse vk F ms).qEvals ∧
      c.pi = (Abs.parse vk F ms).pi := by
  sorry

end Midfall.Security.Abstract
