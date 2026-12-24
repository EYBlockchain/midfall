import Midfall.Reference.Verdict
import Midfall.Spec.Schedule
import Midfall.Spec.Assumptions.Codec

/-!
# Local stand-ins for Core definitions (layer A)

* What this file is: the Core definitions of SECURITY-SPEC §5 that layer A needs, written here
  because `Core/` did not yet have them when layer A was written. **Clearly marked stand-ins**:
  replace each by its Core namesake when `Core/Key.lean` and `Core/Challenges.lean` compile.
* What it is for: the hypotheses of T1 (`EnvOk`, `SrsOf`, `KeyShape`) and the challenge record.
* Where it sits: imports the Reference verdict and the schedule; used by every `Abstract/` file.
* Main declarations: `Challenges`, `EnvOk`, `SrsOf`, `KeyShape`.
* How to read it: each structure lists one field per hypothesis, with its reason.
* What it does not do: `DomainOk` and `KeyOf` are not here (T1 needs neither; see chapter A §6).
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

/-- [stand-in for Core `Challenges`] The challenges of one run, by name (SPEC §5.8). `x3` is the
    value after the optional 128-bit cut. -/
structure Challenges (F : Type) where
  /-- The user challenges, in index order. -/
  user : List F
  θ : F
  β : F
  γ : F
  trash : F
  y : F
  x : F
  x1 : F
  x2 : F
  x3 : F
  x4 : F

/-- [stand-in for Core `EnvOk`] What T1 needs of the environment and features (SPEC §5.6). -/
structure EnvOk (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) : Prop where
  /-- Scalars encode injectively in 32 bytes (`schedWire_schedule`). -/
  small : p ≤ 2 ^ 256
  /-- The point codec is canonical (`verify_iff_msgs`, `schedWire_schedule`). -/
  codec : Midfall.Assumptions.G1CodecLaws E.g1
  /-- No dummy queries: they change the schedule (D17). -/
  dummy : E.dummyQueries = false
  /-- The committed instance column is present (D17). -/
  committed : F.committedInstances = true

/-- [stand-in for Core `SrsOf`] `params` is the `G₂` part of the setup with secret `τ` (D5). -/
def SrsOf (τ : Fr p) (params : ParamsVerifierKZG G₁ G₂) : Prop :=
  params = ParamsVerifierKZG.ofParams P.g₂ (gsmul τ P.g₂)

/-- [stand-in for Core `KeyShape`] The key-only conditions under which the read schedule is a
    function of the key and every key-only failure site of the run is excluded (R/01 (e.0)). -/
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

/-- `SrsOf` can hold: it holds of the parameters it names. -/
example (τ : Fr p) : SrsOf (G₁ := G₁) τ (ParamsVerifierKZG.ofParams P.g₂ (gsmul τ P.g₂)) := rfl

end Midfall.Security.Abstract
