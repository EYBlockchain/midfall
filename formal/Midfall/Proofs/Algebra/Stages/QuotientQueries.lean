import Midfall.Proofs.Algebra.Stages.Early
import Midfall.Proofs.Algebra.Stages.Opening
import Midfall.Proofs.Algebra.Stages.QuotientFamilies
import Midfall.Proofs.Algebra.Stages.TranscriptStep

/-!
# Midfall.Proofs.Algebra.Stages.QuotientQueries: the quotient block and the Rust linearization

## Purpose
What the comparison of `quotientT` with the Reference's `linearize` (`Stages/QuotientV/`) is stated
with. No machine words. Layer: algebra (SPEC §10), part 2.

The Reference evaluates the identities, folds them into one query for the linearized polynomial,
and collects the queries for the opening argument. The contract has no such list: it has the value
at `QUOTIENT_EVAL_MPTR`, the buckets, and the plan's list `ProtocolPlan.queries`. `QueriesMatch`
(`Stages/Opening.lean`) says when the two are the same.

The contract's tag of an identity is a bucket (`Target`), the Reference's is a column; the
translation is `Target.key` of the quotient's compiler (`Midfall/Proofs/Quotient/Gates.lean`).

## Main definitions
* `QRef`: **the hypotheses of the comparison**: a planned key, and the two runs up to the
  evaluations.

## Main statements
None. The hypotheses are put together where the relations are: `stageAgrees_of`
(`Stages/Glue/Agrees.lean`).

## Proof strategy
None: definitions only.

## Assumptions
None. Two fields of `QRef` are facts about the key without which the comparison is false; the
planner checks both (PLAN §3 decision 90):
* `queried` (in `QPlanned`): every column of the permutation argument has its query, with its phase.
  For a key without this the Reference panics on every proof (`plonk/circuit.rs:2074`, `2084`,
  `2094`).
* `weight`: the key's `barycentric_weight` is `n⁻¹`. The contract computes `n⁻¹`; the Reference
  reads the field.

## Not covered
The comparison itself: `linearize_ok` and `linearize_err` (`Stages/QuotientV/Linearize.lean`).

## References
`proofs/src/plonk/verifier.rs:475-647`; `Midfall/Reference/Exec/Verifier.lean` (`linearize`);
`Midfall/Spec/Exclusions.lean` (`linearizeAt`, `lookupInvertSite`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Gen (Plan QuotientSizes QuotientBlock CompiledQuotient domainOk)

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]

/-- **The setting of the comparison.**

    In words: the planner gave `p` and `Q` for the key `vk` with its commitments encoded; the
    Reference runs with Rust's `δ`; the typed transcript gave the reads `rd`, the Reference's first
    half the trace `tr` and the evaluations `alg` on the same proof (`FirstHalf`); and the Lagrange
    block gave `lg`, so `x` is not in the domain.

    Nothing is asked of the challenges: `x = 0`, `y = 0` and equal challenges are covered. -/
structure QRef (E : VerifierEnv r G₁ G₂ Gₜ) (H : Hash) (F : Features) (p : Plan)
    (vk : VerifyingKey (Fr r) G₁) (Q : QuotientBlock) (D : QSteps) (inst : Array (Fr r))
    (rd : Reads (Fr r) G₁) (lg : Lagr (Fr r)) (tr : VerifierTrace (Fr r) G₁)
    (alg : Verifier.AlgebraRead (Fr r) G₁) (t₁ : Transcript) : Prop extends QPlanned p vk Q D where
  /-- The planned key is the typed key with every commitment encoded (`Decodes.key`). -/
  encoded : ∃ f : G₁ → Bytes, p.input.vk = vk.mapG f
  /-- The facts of the key that the planner's checks give. -/
  key : TraceKey vk F p.protocol
  /-- The key's `barycentric_weight` is the inverse of the number of rows. -/
  weight : vk.domain.barycentricWeight = ((2 ^ vk.domain.k : ℕ) : Fr r)⁻¹
  /-- Rust's generator of the cosets of the permutation argument (`RustConstants.delta`). -/
  delta : E.delta = frDelta
  /-- The first half of the two runs. -/
  first : FirstHalf E H F p vk inst rd tr alg t₁
  /-- The Lagrange block's result: `x` is not in the domain. -/
  lagrange : lagrangeT p vk inst rd = some lg

end

end Midfall.Proofs.Algebra.Stages
