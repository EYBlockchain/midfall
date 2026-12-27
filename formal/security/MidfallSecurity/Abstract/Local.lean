import Midfall.Reference.Verdict
import Midfall.Spec.Schedule
import Midfall.Spec.Assumptions.Codec
import MidfallSecurity.Core.Challenges
import MidfallSecurity.Core.Key

/-!
# Local definitions of layer A, after the switch to Core

* What this file is: what layer A needs of SECURITY-SPEC §5 and Core does not give in the same
  meaning. Since phase 1 (2026-12-27) the challenge record, the environment hypothesis and the
  setup hypothesis are Core's (`Core/Challenges.lean`, `Core/Key.lean`: `Challenges`, `EnvOk`,
  `SrsOf`); this file keeps one **clearly marked stand-in**, `KeyShape`, because Core's
  `KeyShape` is a strictly stronger predicate (it adds conditions T1 does not need), and the
  bridge `KeyShape.ofCore` from Core's to this one.
* What it is for: the key hypothesis of T1 (`challenge_eq`, `verify_congr_of_queries`,
  `verify_refines_abs`).
* Where it sits: imports the Reference verdict, the schedule and Core's `Challenges` and `Key`;
  used by every `Abstract/` file.
* Main declarations: `KeyShape` [stand-in], `KeyShape.ofCore` [proved].
* How to read it: each field of `KeyShape` is one key-only condition, with its reason.
* What it does not do: `DomainOk` and `KeyOf` are Core's and T1 needs neither (chapter A §6).
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Reference Midfall.Reference.Schedule

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- [stand-in, kept: Core's `KeyShape` differs in meaning] The key-only conditions under which
    the read schedule is a function of the key and every key-only failure site of the run is
    excluded (R/01 (e.0)). Core's `Midfall.Security.KeyShape` is `TraceKey` at the key's own plan,
    `PointSetsFixed`, and blinding factors `b` with `b + 1 < n`: it implies this one
    (`KeyShape.ofCore`) and adds the conditions `TraceKey.rotations`, `instances`, `rows`,
    `selectors`, `evals` and `b + 1 < n`, which T1 does not use. Replacing this stand-in by Core's
    would add hypotheses to T1, so it is kept. -/
structure KeyShape (vk : VerifyingKey (Fr p) G₁) (F : Features) : Prop where
  /-- Two instance columns: the committed one and `inst` (`parseTrace` shape check). -/
  columns : vk.cs.numInstanceColumns = 2
  /-- The number of point sets does not change at `x = 0` (`schedRead_schedule`). -/
  pointSets : PointSetsFixed vk F
  /-- The verifier and the prover count alike (`CountsAgree`, D10). -/
  counts : CountsAgree vk F
  /-- No hole in the phases of advice columns or challenges (D8). -/
  adviceSize : vk.cs.adviceColumnPhase.size = vk.cs.numAdviceColumns
  /-- Same, for challenges. -/
  challengeSize : vk.cs.challengePhase.size = vk.cs.numChallenges
  /-- Every challenge is squeezed in an existing phase (D8). -/
  challenges : ∀ ph ∈ vk.cs.challengePhase.toList, ph.val < vk.cs.phases.length
  /-- The permutation chunk length `csDegree - 2` is positive (`permutation.rs:237`). -/
  degree : 3 ≤ vk.csDegree
  /-- Every lookup can be chunked (`chunkByDegree`). -/
  chunks : ∀ l ∈ vk.cs.lookups.toList, ∃ c, l.chunkByDegree vk.csDegree = .ok c
  /-- The blinding factors are computable (`blindingFactors`). -/
  blinding : ∃ b, vk.cs.blindingFactors = .ok b

/-- `SrsOf` (Core's) can hold: it holds of the parameters it names. -/
example (τ : Fr p) : SrsOf (G₁ := G₁) τ (ParamsVerifierKZG.ofParams P.g₂ (gsmul τ P.g₂)) := rfl

omit [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
/-- **In words.** Core's key-shape condition implies layer A's. **Hypotheses.** `h`: Core's
    `KeyShape vk F` (the field `shape` of Core's `KeyOf`). **Does not say** the converse (Core's
    asks more: `b + 1 < n` and six more fields of `TraceKey`). **Proof.** Field by field: every
    field of the stand-in is a field of `TraceKey` or of Core's `KeyShape`, the blinding one with
    its bound dropped. Used to feed `KeyOf.shape` to T1. -/
theorem KeyShape.ofCore {vk : VerifyingKey (Fr p) G₁} {F : Features}
    (h : Midfall.Security.KeyShape vk F) : KeyShape vk F where
  columns := h.trace.columns
  pointSets := h.pointSets
  counts := h.trace.counts
  adviceSize := h.trace.adviceSize
  challengeSize := h.trace.challengeSize
  challenges := h.trace.challenges
  degree := h.trace.degree
  chunks := h.trace.chunks
  blinding := h.blinding.elim fun b hb => ⟨b, hb.1⟩

end Midfall.Security.Abstract
