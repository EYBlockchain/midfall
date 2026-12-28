import Midfall.Reference.Verdict
import Midfall.Spec.Schedule
import Midfall.Spec.Assumptions.Codec
import MidfallSecurity.Core.Challenges
import MidfallSecurity.Core.Key

/-!
# Local definitions of layer A, after the switch to Core

* What this file is: the entry point of layer A into Core. Since phase 1 (2026-12-27) the
  challenge record, the environment hypothesis and the setup hypothesis are Core's
  (`Core/Challenges.lean`, `Core/Key.lean`: `Challenges`, `EnvOk`, `SrsOf`). Since wave 2
  (decision S18(a), 2026-12-27) the key hypothesis is Core's `KeyShape` as well: the local
  stand-in of the same name, and its bridge `KeyShape.ofCore`, are gone. Every `KeyShape vk F` in
  `Abstract/` now names `Midfall.Security.KeyShape` (namespace resolution: no declaration of that
  name is left in `Midfall.Security.Abstract`).
* What it is for: the imports every `Abstract/` file needs, and one sanity example.
* Where it sits: imports the Reference verdict, the schedule and Core's `Challenges` and `Key`;
  used by every `Abstract/` file.
* Main declarations: none (one `example`).
* How to read it: Core's `KeyShape` is `TraceKey` at the key's own plan (two instance columns,
  instance queries at rotation 0, `n = 2^k`, phases total, `csDegree ≥ 3`, lookups chunkable,
  `CountsAgree`, no repeated evaluation), `PointSetsFixed`, and blinding factors `b` with
  `b + 1 < n`. The field `TraceKey.rows` is why the switch was made: the run computes
  `x^(n-1)·x`, the abstract verifier `x^n`, and they agree because `n ≥ 1`.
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

/-- `SrsOf` (Core's) can hold: it holds of the parameters it names. -/
example (τ : Fr p) : SrsOf (G₁ := G₁) τ (ParamsVerifierKZG.ofParams P.g₂ (gsmul τ P.g₂)) := rfl

end Midfall.Security.Abstract
