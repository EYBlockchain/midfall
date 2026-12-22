import Midfall.Gen.Plan.Schedule

/-!
# Midfall.Proofs.Algebra.Schedule.Layout: the schedule is the generator's calldata layout

## Purpose
The generator lays the proof out in the calldata by a plan: groups of points, a number of
evaluations, a number of point sets (`RepackedProofLayoutPlan`). It counts them from the protocol
it derives from the key. The schedule counts them the way the verifier reads them. This file
proves that the two layouts are the same list of kinds, if the two count alike
(`CountsAgree`). Algebra layer (docs/SPEC.md §3); the bridge from the schedule to the contract's
calldata positions.

## Main definitions
None; the plan `schedulePlan` and the counts are in `Midfall/Gen/Plan/Schedule.lean`.

## Main statements
* `commitReads_eq`, `evalReads_eq`: the two parts of the schedule are `prefixCount` points and
  `evalCount` scalars.
* `schedule_eq`, `schedule_length`, `scheduleCut_eq`: the schedule and its cut in terms of these
  counts.
* `schedule_eq_slots`: under `CountsAgree`, `schedule vk F` is the slot list of `schedulePlan`.
* `schedule_ne_slots`: without `CountsAgree` for the fixed columns, it is not.

## Proof strategy
Both sides are made of repeated kinds. A concatenation of blocks of one kind is one block of the
summed length, so everything reduces to equations between sums, which `omega` or the lemmas on the
plan's left fold (`Midfall/Reference/Calldata/Codec.lean`) settle. The plan drops empty groups,
which does not change a sum.

## Assumptions
`CountsAgree vk F` for `schedule_eq_slots`: a computation on the key. It holds on 22 of the 23
corpus circuits (`test/corpus/ScheduleMain.lean`) and fails on `ethereum-signature`, where the
verifier reads fewer fixed-column evaluations than the contract has slots.

## References
docs/SPEC.md §2.5; Rust: `proofs/solidity-verifier/src/lowering/protocol/mod.rs:433-520`,
`:628-656`, `proofs/solidity-verifier/src/lowering/calldata.rs:93-110`.
-/

set_option autoImplicit false

namespace Midfall.Reference

open Midfall Midfall.Halo2 Midfall.Lowering

namespace Schedule

variable {p : ℕ} {G : Type}

/-- Blocks of one kind, one for each element, are one block. -/
theorem flatMap_replicate {α β : Type} (l : List α) (f : α → Nat) (b : β) :
    (l.flatMap fun a => List.replicate (f a) b) = List.replicate (l.map f).sum b := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, ih, List.replicate_append_replicate, List.map_cons, List.sum_cons]

/-- **The first part of the schedule is a block of `prefixCount` points.** -/
theorem commitReads_eq (vk : VerifyingKey (Fr p) G) (F : Features) :
    commitReads vk F = points (prefixCount vk F) := by
  have h1 := flatMap_replicate (advicePhaseCounts vk.cs) id WireSlot.g1
  have h2 := flatMap_replicate (helperCounts vk) (· + 1) WireSlot.g1
  simp only [id_eq, List.map_id_fun, List.replicate_succ'] at h1 h2
  unfold commitReads prefixCount points
  rw [h1, h2]
  simp only [List.replicate_append_replicate]

/-- **The second part is a block of `evalCount` scalars.** -/
theorem evalReads_eq (vk : VerifyingKey (Fr p) G) (F : Features) :
    evalReads vk F = scalars (evalCount vk F) := by
  have h := flatMap_replicate (helperCounts vk) (· + 3) WireSlot.fr
  unfold evalReads evalCount scalars
  rw [h]
  simp only [List.replicate_append_replicate]

end Schedule

open Schedule

variable {p : ℕ} [Fact (Nat.Prime p)] {G : Type}

/-- **The schedule in one line**: points, evaluations, a point, one scalar per point set, a
    point. -/
theorem schedule_eq (vk : VerifyingKey (Fr p) G) (F : Features) :
    schedule vk F = points (prefixCount vk F) ++ scalars (evalCount vk F) ++
      openReads (pointSetCount vk F) := by
  rw [schedule, commitReads_eq, evalReads_eq]

/-- The number of messages of a proof. -/
theorem schedule_length (vk : VerifyingKey (Fr p) G) (F : Features) :
    (schedule vk F).length = prefixCount vk F + evalCount vk F + pointSetCount vk F + 2 := by
  rw [schedule_eq]
  simp only [openReads, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

omit [Fact (Nat.Prime p)] in
/-- The cut is behind the points and the evaluations. -/
theorem scheduleCut_eq (vk : VerifyingKey (Fr p) G) (F : Features) :
    scheduleCut vk F = prefixCount vk F + evalCount vk F := by
  simp [scheduleCut, commitReads_eq, evalReads_eq]

/-- The generator's plan has the verifier's number of points, if they agree on the number of
    quotient limbs. -/
theorem schedulePlan_prefix {vk : VerifyingKey (Fr p) G} {F : Features}
    (h : quotientLimbs vk F = if F.outerSingleHCommitment then 1 else vk.csDegree - 1) :
    (schedulePlan vk F).prefixG1Count = prefixCount vk F := by
  -- The plan's left fold is a sum; dropping empty groups does not change it.
  have hsum : ∀ l : List Nat, l.foldl (fun a n => a + n) 0 = l.sum := fun l => by
    rw [List.sum_eq_foldl]
  have hfilter : ∀ l : List Nat, (l.filter (· != 0)).sum = l.sum := fun l => by
    rw [← hsum, ← hsum, foldl_add_filter_ne_zero]
  have hpairs : ((helperCounts vk).flatMap fun n => [n, 1]).sum =
      ((helperCounts vk).map (· + 1)).sum := by
    rw [← hsum, foldl_flatMap_pair, hsum]
  show ((schedulePlan vk F).g1Groups).foldl (fun a n => a + n) 0 = _
  rw [hsum]
  unfold schedulePlan prefixCount
  dsimp only
  rw [← h]
  split
  · simp only [List.sum_append, hfilter, hpairs, List.sum_cons, List.sum_nil]
    omega
  · rename_i ht
    have ht : vk.cs.trashcans.size = 0 := by simpa using ht
    simp only [List.sum_append, hfilter, hpairs, List.sum_cons, List.sum_nil, ht]
    omega

/-- **The read schedule is the calldata layout of the generator's plan.**

    In plain words: at every position where the verifier reads a point the plan has a 128-byte
    point slot, and at every position where it reads a scalar the plan has a word, in the same
    order.

    * Hypothesis `CountsAgree vk F`: the generator's and the verifier's counts of fixed-column
      evaluations, permutation evaluations and quotient limbs are equal. Without the first one the
      statement is false (`schedule_ne_slots`).
    * The plan's counts are the explicit functions of the key in `schedulePlan`; the corpus test
      compares them with the ones the Rust generator recorded.
    * What it does not say: that the certified generator computes this plan. The algebra proof
      compares the generator's own plan with the schedule: `planKinds_eq_schedule`
      (`Midfall/Proofs/Algebra/Stages/Entry/Kinds.lean`). -/
theorem schedule_eq_slots {vk : VerifyingKey (Fr p) G} {F : Features} (h : CountsAgree vk F) :
    schedule vk F = (schedulePlan vk F).slots := by
  obtain ⟨hf, hp, hq⟩ := h
  have he : (schedulePlan vk F).numEvals = evalCount vk F := by
    simp only [schedulePlan, evalCount, hf, hp]
  rw [schedule_eq, Generator.RepackedProofLayoutPlan.slots, schedulePlan_prefix hq, he]
  simp only [openReads, schedulePlan, List.append_assoc]

/-- **The condition is needed**: if the counts agree except for the fixed columns, the schedule is
    not the plan's layout. This is the case of the corpus circuit `ethereum-signature`, whose key
    opens six fixed columns at two rotations. -/
theorem schedule_ne_slots {vk : VerifyingKey (Fr p) G} {F : Features}
    (hp : vk.permutation.commitments.size = vk.cs.permutation.columns.size)
    (hq : quotientLimbs vk F = if F.outerSingleHCommitment then 1 else vk.csDegree - 1)
    (hf : fixedEvals vk ≠ openedFixedQueries vk) :
    schedule vk F ≠ (schedulePlan vk F).slots := by
  -- The two lists have different lengths.
  intro h
  have h := congrArg List.length h
  rw [schedule_length, Generator.RepackedProofLayoutPlan.slots, schedulePlan_prefix hq] at h
  simp only [schedulePlan, evalCount, hp, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil] at h
  omega

end Midfall.Reference
