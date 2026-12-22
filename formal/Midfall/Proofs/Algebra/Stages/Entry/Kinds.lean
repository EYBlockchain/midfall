import Midfall.Proofs.Algebra.Stages.Entry.Checks
import Midfall.Proofs.Algebra.Schedule.Layout
import Midfall.Proofs.Algebra.Schedule.Opening
import Midfall.Proofs.Algebra.Stages.TranscriptVTotal

/-!
# Midfall.Proofs.Algebra.Stages.Entry.Kinds: the plan's messages are the Reference's

## Purpose
The contract reads the proof at positions that the planner computes from its counts (`planKinds`).
The Reference verifier reads the messages of `schedule`, one after the other. This file shows that
the two are the same list of kinds. Layer: algebra (SPEC §10), part 1, group WE of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `Entry.commitmentG1s_eq`, `Entry.evals_length`, `Entry.sets_length`: the plan's three counts are
  the counts of the schedule.
* `planKinds_eq_schedule`: **the kinds of the plan are the schedule of the Reference**.

## Proof strategy
Both lists are blocks of one kind: points, scalars, a point, scalars, a point (`schedule_eq`). So
three numbers are to be compared. The first two are sums over the lists of the plan; `CountsAgree`,
which the planner checks, says that the fixed columns, the permutation's columns and the quotient's
limbs are counted alike. The third is the number of point sets: both sides group the same queries,
and sorting the groups does not change their number. The counts are those of the raw key; the
schedule does not look at a commitment (`schedule_mapG`), so it is the same for the typed key.

## Assumptions
None.

## Not covered
Where a message is in the calldata: `Entry/Calldata.lean` (`cd_msg`).

## References
`Midfall/Gen/Plan/Schedule.lean`, `Midfall/Gen/Plan/Protocol.lean`; Rust
`proofs/solidity-verifier/src/lowering/protocol/mod.rs:404-492`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Gen (Plan ProtocolPlan QuotientSizes)

namespace Entry

/-! ### The lengths of the plan's lists -/

/-- The evaluations of `n` permutation products are three each, but two for the last one. -/
theorem permEvals_length (P : ProtocolPlan) : ∀ i n : ℕ,
    (P.permEvals i n).length = Schedule.permEvals n
  | _, 0 => rfl
  | i, n + 1 => by
      have h := permEvals_length P (i + 1) n
      unfold Schedule.permEvals at h ⊢
      rw [ProtocolPlan.permEvals]
      simp only [List.length_append, List.length_cons, List.length_nil, h]
      split <;> simp <;> omega

/-- The evaluations of the lookups: the helpers of each, and three more. -/
theorem lookupEvals_length : ∀ (l : ℕ) (ns : List ℕ),
    (ProtocolPlan.lookupEvals l ns).length = (ns.map (· + 3)).sum
  | _, [] => rfl
  | l, n :: ns => by
      rw [ProtocolPlan.lookupEvals]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range, lookupEvals_length (l + 1) ns, List.map_cons, List.sum_cons]
      omega

/-- Adding 1 to every number of a list adds its length to the sum. -/
theorem sum_succ (l : List ℕ) : (l.map (· + 1)).sum = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

variable {I : GenInput} {z : QuotientSizes} {p : Plan}

/-- **The plan's points before the evaluations** are as many as the schedule's. -/
theorem commitmentG1s_eq (h : Checked I z p) :
    p.layout.commitmentG1s = Schedule.prefixCount I.vk (Features.of I.render) := by
  have hl : (Schedule.helperCounts I.vk).length = I.vk.cs.lookups.size := by
    simp [Schedule.helperCounts]
  show (p.protocol.advicePhases.map List.length).sum + p.protocol.helpers.length +
    p.protocol.permSets + p.protocol.helpers.sum + p.protocol.helpers.length + p.protocol.trash +
    p.protocol.limbs = _
  rw [h.protocol]
  show ((I.vk.cs.phases.map (Schedule.phaseColumns I.vk.cs)).map List.length).sum +
    (Schedule.helperCounts I.vk).length + Schedule.permSets I.vk +
    (Schedule.helperCounts I.vk).sum + (Schedule.helperCounts I.vk).length +
    I.vk.cs.trashcans.size + Schedule.quotientLimbs I.vk (Features.of I.render) = _
  unfold Schedule.prefixCount Schedule.advicePhaseCounts
  rw [List.map_map, sum_succ, hl]
  simp only [Function.comp_def]
  omega

/-- **The plan's evaluations** are as many as the schedule's. Here the check `CountsAgree` enters:
    the plan counts the queries of the fixed columns and the columns of the permutation, the
    schedule the columns and the commitments. -/
theorem evals_length (h : Checked I z p) :
    p.layout.numEvals = Schedule.evalCount I.vk (Features.of I.render) := by
  show p.protocol.evals.length = _
  obtain ⟨c1, c2, -⟩ := h.counts
  rw [h.protocol]
  unfold ProtocolPlan.evals Schedule.evalCount
  rw [c1, c2]
  simp only [List.length_append, List.length_map, List.length_range, permEvals_length,
    lookupEvals_length]
  have h1 : (ProtocolPlan.ofKey I.vk (Features.of I.render)).instanceQueries.length =
      Schedule.committedInstanceEvals I.vk (Features.of I.render) := by
    show ((Midfall.Gen.queryKeys I.vk.cs.instanceQueries).filter _).length = _
    unfold Midfall.Gen.queryKeys Schedule.committedInstanceEvals
    rw [List.filter_map, List.length_map]
    rfl
  have h2 : (ProtocolPlan.ofKey I.vk (Features.of I.render)).adviceQueries.length =
      I.vk.cs.adviceQueries.size := by
    show (Midfall.Gen.queryKeys I.vk.cs.adviceQueries).length = _
    simp [Midfall.Gen.queryKeys]
  have h3 : (ProtocolPlan.ofKey I.vk (Features.of I.render)).fixedQueries.length =
      Schedule.openedFixedQueries I.vk := by
    show ((Midfall.Gen.queryKeys I.vk.cs.fixedQueries).filter _).length = _
    unfold Midfall.Gen.queryKeys Schedule.openedFixedQueries
    rw [List.filter_map, List.length_map]
    rfl
  rw [h1, h2, h3]
  rfl

/-- **The plan's point sets** are as many as the schedule's: both group the queries of the key at
    the challenge 1, and the plan then sorts the groups. -/
theorem sets_length (h : Checked I z p) :
    p.layout.numPointSets = Schedule.pointSetCount I.vk (Features.of I.render) := by
  show p.sets.length = _
  have hs := h.sets
  unfold Midfall.Gen.pointSets at hs
  unfold Schedule.pointSetCount Schedule.pointSetsAt
  split at hs
  · cases hs
  · next coms sets hc =>
    rw [hc]
    rw [← Except.ok.inj hs, List.length_map, (sortById_perm _ _).length_eq,
      List.length_range]
    rfl

end Entry

open Entry

/-- **The kinds of the plan are the schedule of the Reference.**

    In words: for a key that the planner accepts, the kinds read off the plan's counts (`planKinds`)
    are the kinds of the messages that the Reference verifier reads, in the order in which it reads
    them, for the typed key `vk`. -/
theorem planKinds_eq_schedule {I : GenInput} {z : QuotientSizes} {p : Plan} {G : Type}
    {vk : VerifyingKey (Fr r) G} {f : G → Bytes} (hp : Plan.of I z = .ok p)
    (hvk : I.vk = vk.mapG f) : planKinds p = schedule vk (Features.of I.render) := by
  have h := checked_of_plan hp
  rw [← schedule_mapG vk f, ← hvk, schedule_eq, planKinds, commitmentG1s_eq h, evals_length h,
    sets_length h]
  simp only [Schedule.openReads, List.append_assoc]

end Midfall.Proofs.Algebra.Stages
