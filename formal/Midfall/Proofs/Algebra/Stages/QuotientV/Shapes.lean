import Midfall.Proofs.Algebra.Stages.QuotientGates
import Midfall.Proofs.Algebra.Stages.QuotientQueries
import Midfall.Proofs.Algebra.Stages.TranscriptVKey
import Midfall.Proofs.Algebra.Schedule.Queries

/-!
# Midfall.Proofs.Algebra.Stages.QuotientV.Shapes: the sizes of the first half's records

## Purpose
The Reference verifier's linearization reads arrays by number: the evaluations by the number of a
query, the commitments by the number of a column. Where a number is too large, Rust panics. This
file proves that for a planned key every such number is in range. It has no values, only sizes and
column numbers. Layer: algebra (SPEC §10), part 2, group V5 of docs/STAGES.md.

## Main definitions
* `QueryKey`: the facts about the key that the queries need beside `TraceKey`.

## Main statements
* `QRef.queryKey`: a planned key has these facts.
* `shapes_ok`: **the records of the first half have the sizes of the key**, and the targets of the
  identities are buckets whose column has a commitment.

## Proof strategy
`QueryKey` is read off the planner's list of checks (`keyChecks`) and its check of the counts
(`checkCounts_ok`). For the sizes, `traceOf` and `algebraOf` are unfolded: they build each list
from a count of the plan, and the plan's counts are the key's (`TraceKey.plan`). For the targets,
the typed gates have the compiler's targets (`gate_targets`), which are in range (`gateIds_sel`);
all other identities have the main fold as target.

## Assumptions
None beside the setting `QRef`.

## Not covered
The values of commitments and evaluations: `QuotientV/Collect.lean`.

## References
`Midfall/Gen/Plan/Protocol.lean` (`keyChecks`), `Midfall/Proofs/Algebra/Schedule/Walk.lean`
(`TraceShape`, `AlgebraShape`), `Stages/QuotientV/Linearize.lean` (the table of all failure sites).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Reference.Schedule (TraceShape AlgebraShape committedColumns)
open Midfall.Gen (Plan QuotientBlock ProtocolPlan)
open Midfall.Gen.Quotient (Target selectorCols)

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {E : VerifierEnv r G₁ G₂ Gₜ} {H : Hash} {F : Features} {p : Plan}
  {vk : VerifyingKey (Fr r) G₁} {Q : QuotientBlock} {D : QSteps} {inst : Array (Fr r)}
  {rd : Reads (Fr r) G₁} {lg : Lagr (Fr r)} {tr : VerifierTrace (Fr r) G₁}
  {alg : Verifier.AlgebraRead (Fr r) G₁} {t₁ : Transcript}

/-- **What the comparison uses of the planner's checks**, beside `TraceKey`: every query of a
    column has a commitment, and the blinding factors can be computed.

    Each field excludes a panic of the Reference: `fixed` with `fixedQueries` the one at
    `plonk/verifier.rs:640` (and with the selectors' columns the one at
    `linearization/verifier.rs:84`), `adviceQueries` the one at `plonk/verifier.rs:605`, `blinding`
    the one at `circuit.rs:2510`. No field is an assumption: `QRef.queryKey` proves all of them. -/
structure QueryKey {G : Type} (vk : VerifyingKey (Fr r) G) : Prop where
  /-- One commitment for each fixed column (`PlanError.keyShape`, "fixed commitments"). -/
  fixed : vk.fixedCommitments.size = vk.cs.numFixedColumns
  /-- An advice query is of an existing column (`PlanError.keyShape`, "advice queries"). -/
  adviceQueries : ∀ e ∈ vk.cs.adviceQueries, e.1.index < vk.cs.numAdviceColumns
  /-- So is a fixed query (`PlanError.keyShape`, "fixed queries"). -/
  fixedQueries : ∀ e ∈ vk.cs.fixedQueries, e.1.index < vk.cs.numFixedColumns
  /-- The blinding factors exist (`PlanError.blindingFactors`). -/
  blinding : ∃ b, vk.cs.blindingFactors = .ok b

/-- **A planned key has these facts.**

    In words: the planner accepted the input (`QRef.plan`), and the input's key is the typed key
    with its points encoded (`QRef.encoded`), which changes neither the counts nor the queries. So
    the checks that the planner made on the input hold for the typed key. Used by `shapes_ok` and
    `collect_ok`. -/
theorem QRef.queryKey (S : QRef E H F p vk Q D inst rd lg tr alg t₁) : QueryKey vk := by
  obtain ⟨I, z, hp⟩ := S.plan
  obtain ⟨f, hf⟩ := S.encoded
  rw [plan_input hp] at hf
  have h := checked_of_plan hp
  have hb := h.blinding
  obtain ⟨-, k1, -, -, -, -, -, -, k2, -, k3, -⟩ := h.key
  rw [hf] at hb k1 k2 k3
  exact ⟨by simpa [VerifyingKey.mapG] using k1, k2, k3, hb⟩

/-- **The records of the first half have the sizes of the key**, and the targets of the identities
    are buckets with a commitment.

    In words, for a planned key and a run whose first half agrees with the reads (`QRef`):
    * the trace and the record of the evaluations have as many entries as the key has columns,
      queries, lookups and so on (`TraceShape`, `AlgebraShape`);
    * the columns of the simple selectors are different, and each has a fixed commitment;
    * the bucket number of every identity is the position of a simple selector.

    Not said: any value. Used by `linearize_cases` (`QuotientV/Linearize.lean`): the first two parts
    are the hypotheses of `linearize_queries`, the others those of `linCom_ok`. -/
theorem shapes_ok
    (S : QRef E H F p vk Q D inst rd lg tr alg t₁) :
    TraceShape vk tr ∧ AlgebraShape vk (committedColumns F) alg ∧
      (selectorCols vk.cs).Nodup ∧
      (∀ c ∈ selectorCols vk.cs, c < vk.fixedCommitments.size) ∧
      ∀ i ∈ identsT (idInOf p.protocol vk rd lg) vk.cs vk.csDegree frDelta, ∀ s, i.1 = .sel s →
        s < (selectorCols vk.cs).length := by
  -- the plan's counts are the key's; one row of instances is committed
  have hP := S.key.plan
  have hc : committedColumns F = 1 := by unfold committedColumns; rw [S.key.committed]; rfl
  have hh : (ProtocolPlan.ofKey vk F).helpers = Schedule.helperCounts vk := rfl
  rw [S.first.trace, S.first.algebra, hP]
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, ⟨hc.symm, rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [traceOf, permComsOf, ProtocolPlan.ofKey]
  · simp only [traceOf, hh, List.map_cons, List.map_nil]
    exact congrArg (· :: []) (List.ext_getElem (by simp) fun i _ _ => by simp [lookupComsOf])
  · simp [traceOf, ProtocolPlan.ofKey]
  · simp [algebraOf, ProtocolPlan.ofKey, S.key.counts.2.1]
  · simp [algebraOf, ProtocolPlan.ofKey]
  · simp only [algebraOf, hh, List.map_cons, List.map_nil]
    exact congrArg (· :: []) (List.ext_getElem (by simp) fun i _ _ => by
      simp [lookupComsOf, lookupEvalsOf])
  · simp [algebraOf, ProtocolPlan.ofKey]
  · exact List.nodup_range.filter _
  · intro c hc
    rw [S.queryKey.fixed]
    exact List.mem_range.1 (List.mem_filter.1 hc).1
  · -- the targets: a gate has the compiler's, every other identity the main fold
    obtain ⟨n, code, K, -⟩ := Midfall.Proofs.Quotient.compiled S.compiled
    intro i hi s hs
    rcases List.mem_append.1 hi with hi | hi
    · have h := List.mem_map_of_mem (f := (·.1)) hi
      rw [gate_targets K.gate] at h
      obtain ⟨g, hg, e⟩ := List.mem_map.1 h
      exact Midfall.Proofs.Quotient.gateIds_sel K.gate g hg s (e.trans hs)
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hi
      cases hs
end
end Midfall.Proofs.Algebra.Stages
