import Midfall.Reference.Calldata.Codec
import Midfall.Spec.Schedule

/-!
# Midfall.Gen.Plan.Schedule: what the verifier reads from a proof, as a function of the key

## Purpose
The Rust verifier takes its messages (curve points and scalars) from the proof one after the
other. Which kind comes at which position is decided by the verifying key and the build's features
alone: this file writes that list down, the *read schedule*. It is the shape the contract's
calldata has, so it is what lets the algebra proof speak of a message list instead of proof bytes.
Layer 3 (`Gen`) of SPEC §5.3; the names are in the namespace `Midfall.Reference`, beside those of
the verifier they describe. The definitions are Lean-only; that they describe the ported verifier is
proved in `Midfall/Proofs/Algebra/Schedule/`, not claimed here.

The schedule is for the shape the contract supports: one proof, one public-input column, one
committed instance column (none without the feature `committed-instances`), and no dummy queries.

## Main definitions
* `Schedule.commitReads`: the points before the evaluations, in the order they are read.
* `Schedule.evalReads`: the evaluations at the challenge `x`, in the order they are read.
* `Schedule.openReads`: the opening proof: `f_com`, one scalar per point set, `π`.
* `schedule`: the three parts, one after the other. `scheduleCut`: how many messages the first
  two parts have; the run is cut there by `Verifier.readAlgebra` and `Verifier.linearize`.
* `Schedule.prefixCount`, `Schedule.evalCount`: the counts as numbers.
* `schedulePlan`: the generator's repacking plan, counted as the generator counts.

The numbers the key fixes, the opening queries (`Schedule.queryShape`), the number of point sets
(`Schedule.pointSetCount`) and the two conditions `PointSetsFixed` and `CountsAgree` are in
`Midfall/Spec/Schedule.lean`, because the supported class speaks of them.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
docs/SPEC.md §2.3, §2.5. Rust at the pin: `proofs/src/plonk/verifier.rs:105-215` (the points),
`:283-439` (the evaluations), `:576-647` (the queries); `proofs/src/poly/kzg/mod.rs:447-534` (the
opening); `proofs/src/poly/kzg/utils.rs:37-133` (the point sets);
`proofs/solidity-verifier/src/lowering/quotient_numerator/vm/mod.rs:163-206` (the plan).
-/

set_option autoImplicit false

namespace Midfall.Reference

open Midfall Midfall.Halo2 Midfall.Lowering

namespace Schedule

variable {p : ℕ} [Fact (Nat.Prime p)] {G : Type}

/-! ### The numbers the key fixes -/

/-- The advice columns of a phase, in column order (`plonk/verifier.rs:113-121`). -/
def phaseColumns {F : Type} (cs : ConstraintSystem F) (ph : Phase) : List Nat :=
  (List.range cs.numAdviceColumns).filterMap fun i =>
    if (cs.adviceColumnPhase[i]?.map (fun q => q.val)) == some ph.val then some i else none

/-- The number of advice columns of each phase, in phase order. One block of points is read per
    phase (`plonk/verifier.rs:112-128`). -/
def advicePhaseCounts {F : Type} (cs : ConstraintSystem F) : List Nat :=
  cs.phases.map fun ph => (phaseColumns cs ph).length

/-- The number of evaluations of `k` permutation product polynomials: three each, two for the
    last one, none if there is no polynomial (`plonk/permutation/verifier.rs:93-141`). -/
def permEvals (k : Nat) : Nat := 3 * k - 1

/-! ### The schedule, in reading order -/

/-- `n` points. -/
abbrev points (n : Nat) : List WireSlot := List.replicate n .g1

/-- `n` scalars. -/
abbrev scalars (n : Nat) : List WireSlot := List.replicate n .fr

/-- **The points before the evaluations**: the advice commitments phase by phase, one multiplicity
    commitment per lookup, the permutation products, then for each lookup its helpers and its
    accumulator, one commitment per trash argument (`plonk/verifier.rs:105-212`), and the quotient
    limbs (`:283-291`). -/
def commitReads (vk : VerifyingKey (Fr p) G) (F : Features) : List WireSlot :=
  (advicePhaseCounts vk.cs).flatMap points ++ points vk.cs.lookups.size ++ points (permSets vk) ++
    (helperCounts vk).flatMap (fun n => points n ++ [.g1]) ++ points vk.cs.trashcans.size ++
    points (quotientLimbs vk F)

/-- **The evaluations**: the committed instance queries, the advice queries, the fixed columns
    that are no simple selectors, the permutation polynomials, the permutation products, for each
    lookup its multiplicity, its helpers and twice its accumulator, and one per trash argument
    (`plonk/verifier.rs:350-439`). -/
def evalReads (vk : VerifyingKey (Fr p) G) (F : Features) : List WireSlot :=
  scalars (committedInstanceEvals vk F) ++ scalars vk.cs.adviceQueries.size ++
    scalars (fixedEvals vk) ++
    scalars vk.permutation.commitments.size ++ scalars (permEvals (permSets vk)) ++
    (helperCounts vk).flatMap (fun n => scalars (n + 3)) ++ scalars vk.cs.trashcans.size

/-- **The opening proof** for `n` point sets: the point `f_com`, one scalar per point set, the
    point `π` (`poly/kzg/mod.rs:447-534`). -/
def openReads (n : Nat) : List WireSlot := [.g1] ++ scalars n ++ [.g1]

end Schedule

open Schedule

variable {p : ℕ} [Fact (Nat.Prime p)] {G : Type}

/-- **The read schedule**: the kinds of the messages the verifier reads from a proof, in order. -/
def schedule (vk : VerifyingKey (Fr p) G) (F : Features) : List WireSlot :=
  commitReads vk F ++ evalReads vk F ++ openReads (pointSetCount vk F)

/-- **The cut**: how many messages the first half of the run reads, up to and including the last
    evaluation (`runUpToAlgebra`, `Midfall/Spec/Exclusions.lean`). -/
def scheduleCut (vk : VerifyingKey (Fr p) G) (F : Features) : Nat :=
  (commitReads vk F ++ evalReads vk F).length

namespace Schedule

/-! ### The counts, and the generator's plan -/

/-- The number of points before the evaluations. -/
def prefixCount (vk : VerifyingKey (Fr p) G) (F : Features) : Nat :=
  (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size + permSets vk +
    ((helperCounts vk).map (· + 1)).sum + vk.cs.trashcans.size + quotientLimbs vk F

/-- The number of evaluations. -/
def evalCount (vk : VerifyingKey (Fr p) G) (F : Features) : Nat :=
  committedInstanceEvals vk F + vk.cs.adviceQueries.size +
    fixedEvals vk + vk.permutation.commitments.size +
    permEvals (permSets vk) + ((helperCounts vk).map (· + 3)).sum + vk.cs.trashcans.size

end Schedule

/-- **The generator's repacking plan, from the key**, counted as the generator counts. The groups
    of points are those of `ProtocolPlan::commitment_read_groups`
    (`lowering/protocol/mod.rs:628-656`): the non-empty advice phases, the multiplicities and the
    permutation products if there are any, for each lookup its helpers and its accumulator, the
    trash commitments if there are any, the quotient limbs. The evaluations are
    `ProtocolPlan.proof.evals` (`:433-520`). -/
def schedulePlan (vk : VerifyingKey (Fr p) G) (F : Features) :
    Generator.RepackedProofLayoutPlan where
  g1Groups :=
    let groups := (advicePhaseCounts vk.cs).filter (· != 0) ++
      [vk.cs.lookups.size, permSets vk].filter (· != 0) ++
      (helperCounts vk).flatMap fun n => [n, 1]
    (if vk.cs.trashcans.size != 0 then groups ++ [vk.cs.trashcans.size] else groups) ++
      [if F.outerSingleHCommitment then 1 else vk.csDegree - 1]
  numEvals := committedInstanceEvals vk F + vk.cs.adviceQueries.size + openedFixedQueries vk +
    vk.cs.permutation.columns.size + permEvals (permSets vk) +
    ((helperCounts vk).map (· + 3)).sum + vk.cs.trashcans.size
  numPointSets := pointSetCount vk F

end Midfall.Reference
