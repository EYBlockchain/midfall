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
* `QRuns`: the two runs up to the evaluations.
* `QComp`: **the hypotheses of the comparison**: a planned key (`QCommon`), and the two runs. They
  hold for the interpreter's quotient and for the direct one.

## Main statements
None but `QComp.plan`. The hypotheses are put together for every generated contract in `vThms_gen`
(`Midfall/Proofs/Algebra/Main.lean`), with `QuotientOf.common` (`Stages/Glue/Quotient.lean`).

## Proof strategy
None: definitions only.

## Assumptions
None. Two facts about the key are fields because without them the comparison is false; the planner
checks both (PLAN §3 decision 90):
* `queried` (in `QCommon`): every column of the permutation argument has its query, with its phase.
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

/-- **The two runs that are compared**, for the plan `p` and the key `vk`: the planned key is the
    typed one, encoded; the Reference runs with Rust's `δ`; the typed transcript gave the reads
    `rd`, the Reference's first half the trace `tr` and the evaluations `alg` on the same proof
    (`FirstHalf`); and the Lagrange block gave `lg`, so `x` is not in the domain.

    Nothing is asked of the challenges: `x = 0`, `y = 0` and equal challenges are covered. -/
structure QRuns (E : VerifierEnv r G₁ G₂ Gₜ) (H : Hash) (F : Features) (p : Plan)
    (vk : VerifyingKey (Fr r) G₁) (inst : Array (Fr r)) (rd : Reads (Fr r) G₁) (lg : Lagr (Fr r))
    (tr : VerifierTrace (Fr r) G₁) (alg : Verifier.AlgebraRead (Fr r) G₁) (t₁ : Transcript) :
    Prop where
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

/-- **The setting of the comparison**, for both quotients.

    In words: the planner of one of the two quotients succeeded for the key `vk` with its
    commitments encoded (`QCommon`, with some permutation argument, lookups and trash arguments),
    and the two runs are as in `QRuns`. The comparison is about values; it does not depend on how
    the contract computes them. -/
structure QComp (E : VerifierEnv r G₁ G₂ Gₜ) (H : Hash) (F : Features) (p : Plan)
    (vk : VerifyingKey (Fr r) G₁) (inst : Array (Fr r)) (rd : Reads (Fr r) G₁) (lg : Lagr (Fr r))
    (tr : VerifierTrace (Fr r) G₁) (alg : Verifier.AlgebraRead (Fr r) G₁) (t₁ : Transcript) :
    Prop extends QRuns E H F p vk inst rd lg tr alg t₁ where
  /-- What the planner found for the key. -/
  planned : ∃ pp ls ts, QCommon p vk pp ls ts

variable {E : VerifierEnv r G₁ G₂ Gₜ} {H : Hash} {F : Features} {p : Plan}
  {vk : VerifyingKey (Fr r) G₁} {inst : Array (Fr r)}
  {rd : Reads (Fr r) G₁} {lg : Lagr (Fr r)} {tr : VerifierTrace (Fr r) G₁}
  {alg : Verifier.AlgebraRead (Fr r) G₁} {t₁ : Transcript}

/-- The plan is the planner's. -/
theorem QComp.plan (S : QComp E H F p vk inst rd lg tr alg t₁) : ∃ I z, Plan.of I z = .ok p := by
  obtain ⟨_, _, _, T⟩ := S.planned
  exact T.plan

end

end Midfall.Proofs.Algebra.Stages
