import Midfall.Reference.Calldata.Codec
import Midfall.Reference.Exec.Verifier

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
* `Schedule.queryShape`, `Schedule.modelQuery`, `Schedule.pointSetsAt`, `Schedule.pointSetCount`:
  the opening queries as far as the key fixes them, and the number of point sets, computed by the
  verifier's own function `constructIntermediateSets`.
* `PointSetsFixed`: the condition on the key under which that number does not depend on `x`.
* `Schedule.prefixCount`, `Schedule.evalCount`: the counts as numbers.
* `schedulePlan`: the generator's repacking plan, counted as the generator counts.
* `CountsAgree`: the condition on the key under which the verifier's counts and the generator's are
  the same.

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

/-- The number of helper polynomials of a lookup: the chunks `chunk_by_degree` cuts its inputs
    into (`plonk/verifier.rs:161`, `:188`). It is 0 when chunking panics; the verifier then panics
    too, so nothing is claimed of that case. -/
def helperCount {F : Type} (csDegree : Nat) (l : LogupBatchedArgument F) : Nat :=
  match l.chunkByDegree csDegree with
  | .ok c => c.numChunks
  | .error _ => 0

/-- `helperCount` of every lookup, in order. -/
def helperCounts (vk : VerifyingKey (Fr p) G) : List Nat :=
  vk.cs.lookups.toList.map (helperCount vk.csDegree)

/-- The number of permutation product polynomials: one per chunk of `cs_degree - 2` columns
    (`plonk/permutation/verifier.rs:41-47`). -/
def permSets (vk : VerifyingKey (Fr p) G) : Nat :=
  Permutation.numChunksOf vk.cs.permutation.columns.size (vk.csDegree - 2)

/-- The number of commitments to the quotient polynomial (`plonk/verifier.rs:287-291`). -/
def quotientLimbs (vk : VerifyingKey (Fr p) G) (F : Features) : Nat :=
  if F.outerSingleHCommitment then 1 else vk.domain.getQuotientPolyDegree

/-- The number of committed instance columns in the supported shape: one with the feature
    `committed-instances`, none without (`plonk/verifier.rs:46-47`, `:260-268`). -/
def committedColumns (F : Features) : Nat := if F.committedInstances then 1 else 0

/-- The number of instance queries whose evaluation is read from the proof: those of a committed
    column. The others are computed from the public inputs (`plonk/verifier.rs:350-377`). -/
def committedInstanceEvals (vk : VerifyingKey (Fr p) G) (F : Features) : Nat :=
  (vk.cs.instanceQueries.toList.filter fun q => decide (q.1.index < committedColumns F)).length

/-- The number of fixed-column evaluations the verifier reads: one per fixed column that is no
    simple selector (`plonk/verifier.rs:398-401`). This is a count of *columns*. The prover writes,
    and the verifier later uses, one evaluation per *query* of such a column
    (`plonk/prover.rs:860-874`, `plonk/verifier.rs:630-643`); see `openedFixedQueries`. -/
def fixedEvals (vk : VerifyingKey (Fr p) G) : Nat :=
  vk.cs.numFixedColumns - vk.cs.numSimpleSelectors

/-- The number of queries of fixed columns that are no simple selectors: what the prover writes and
    what the generated contract reads (`lowering/protocol/mod.rs:446-452`). It differs from
    `fixedEvals` when such a column is opened at two rotations, or never. -/
def openedFixedQueries (vk : VerifyingKey (Fr p) G) : Nat :=
  (vk.cs.fixedQueries.toList.filter fun q => !vk.cs.hasSimpleSelectorCol q.1.index).length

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

/-! ### The opening queries, as far as the key fixes them

The number of point sets is the number of different sets of points at which a committed polynomial
is opened. `multi_prepare` finds it by grouping the queries. Two queries belong to the same
polynomial when their commitments are the same *object* in memory, which the port records as a
`CommitSlot`; only the linearization commitment, which occurs once, is compared by value. So the
grouping depends on the slot and on the point of each query, and the point is `ω^i · x` with the
rotation `i` fixed by the key. No commitment and no evaluation of the proof enters. -/

/-- One query: the commitment's slot (`none`: the linearization commitment) and the rotation. -/
abbrev QueryShape := Option CommitSlot × Rotation

/-- The queries of the permutation products (`plonk/permutation/verifier.rs:144-182`): each at
    `x` and `ω x`, then all but the last, in reverse order, at the last usable row. -/
def permShape (k blindingFactors : Nat) : List QueryShape :=
  (List.range k).flatMap (fun i =>
    [(some (.permProduct 0 i), .cur), (some (.permProduct 0 i), .next)]) ++
  ((List.range k).reverse.drop 1).map fun i => (some (.permProduct 0 i),
    .value (Permutation.negI32 (Permutation.asI32 (blindingFactors + 1))))

/-- The queries of lookup number `l` with `n` helpers (`plonk/logup/verifier.rs:171-211`). -/
def lookupShape (l n : Nat) : List QueryShape :=
  [(some (.lookupM 0 l), .cur)] ++
    (List.range n).map (fun j => (some (.lookupHelper 0 l j), .cur)) ++
    [(some (.lookupAcc 0 l), .cur), (some (.lookupAcc 0 l), .next)]

/-- The key's blinding factors, 0 when their computation panics (the verifier then panics too). -/
def blinding (vk : VerifyingKey (Fr p) G) : Nat :=
  match vk.cs.blindingFactors with
  | .ok b => b
  | .error _ => 0

/-- **All opening queries, in order** (`plonk/verifier.rs:576-647`): advice, committed instance,
    permutation products, lookups, trash, fixed columns that are no simple selectors, permutation
    polynomials, linearization. -/
def queryShape (vk : VerifyingKey (Fr p) G) (F : Features) : List QueryShape :=
  vk.cs.adviceQueries.toList.map (fun q => (some (.advice 0 q.1.index), q.2)) ++
  (vk.cs.instanceQueries.toList.filter fun q => decide (q.1.index < committedColumns F)).map
    (fun q => (some (.instance_ 0 q.1.index), q.2)) ++
  permShape (permSets vk) (blinding vk) ++
  ((List.range vk.cs.lookups.size).zip (helperCounts vk)).flatMap
    (fun e => lookupShape e.1 e.2) ++
  (List.range vk.cs.trashcans.size).map (fun i => (some (.trash 0 i), .cur)) ++
  (vk.cs.fixedQueries.toList.filter fun q => !vk.cs.hasSimpleSelectorCol q.1.index).map
    (fun q => (some (.fixed q.1.index), q.2)) ++
  (List.range vk.permutation.commitments.size).map (fun i => (some (.sigma i), .cur)) ++
  [(none, .cur)]

/-- A commitment that is only its slot: there is no point in it. -/
def modelCom : Option CommitSlot → CommitmentReference (Fr p) Unit
  | some s => .onePiece s ()
  | none => .linear #[] #[] #[]

/-- The query of a shape at the challenge `x`: the point is `ω^i · x`, the commitment is only its
    slot, the evaluation is 0. -/
def modelQuery (vk : VerifyingKey (Fr p) G) (x : Fr p) (s : QueryShape) :
    VerifierQuery (Fr p) Unit :=
  { point := vk.domain.rotateOmega x s.2, commitmentLabel := .noLabel,
    commitment := modelCom s.1, eval := 0 }

/-- **The number of point sets when the challenge is `x`**: the verifier's own grouping, run on the
    key's queries. `none` when the grouping fails, which means that a polynomial is opened twice at
    one point. -/
def pointSetsAt (vk : VerifyingKey (Fr p) G) (F : Features) (x : Fr p) : Option Nat :=
  match constructIntermediateSets CommitmentReference.beq
      ((queryShape vk F).map (modelQuery vk x)).toArray with
  | .ok (_, sets) => some sets.size
  | .error _ => none

/-- **The number of point sets of the opening proof**: the number at `x = 1`. For every challenge
    other than 0 it is the same number, because multiplying all points by `x` changes no equality
    between them. -/
def pointSetCount (vk : VerifyingKey (Fr p) G) (F : Features) : Nat :=
  (pointSetsAt vk F 1).getD 0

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

/-- **The key's condition**: also when the challenge `x` is 0, the grouping fails or finds the same
    number of point sets.

    At `x = 0` all points are 0. If some polynomial is opened at two rotations, the grouping then
    fails and the verifier rejects; every key with a permutation argument or a lookup is of this
    kind. If every polynomial is opened once, all sets are equal at `x = 0`, and the condition says
    that they are equal at every `x`: all queries have the same rotation. A key with neither
    property makes the number of scalars in the proof depend on whether `x = 0`. It is a computation
    on the key. -/
def PointSetsFixed (vk : VerifyingKey (Fr p) G) (F : Features) : Prop :=
  pointSetsAt vk F 0 = none ∨ pointSetsAt vk F 0 = some (pointSetCount vk F)

instance (vk : VerifyingKey (Fr p) G) (F : Features) : Decidable (PointSetsFixed vk F) :=
  inferInstanceAs (Decidable (_ ∨ _))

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

/-- **The verifier and the generator count alike**, at the three places where they count different
    data of the key.
    * The verifier reads one evaluation per *fixed column* that is no simple selector, the contract
      one per *query* of such a column. They differ when such a column is opened at two rotations;
      the verifier then runs out of evaluations and panics on every proof (`plonk/verifier.rs:410`
      or `:641`), while the contract has the number the prover writes.
    * The verifier reads one evaluation per permutation commitment, the contract one per
      permutation column. Rust's key generation makes the two equal.
    * The verifier takes the number of quotient limbs from the domain, the generator from the
      degree (`cs_degree - 1`, `lowering/protocol/mod.rs:348-352`). Rust's constructor of the
      domain makes the two equal.

    A computation on the key. -/
def CountsAgree (vk : VerifyingKey (Fr p) G) (F : Features) : Prop :=
  fixedEvals vk = openedFixedQueries vk ∧
    vk.permutation.commitments.size = vk.cs.permutation.columns.size ∧
    quotientLimbs vk F = if F.outerSingleHCommitment then 1 else vk.csDegree - 1

instance (vk : VerifyingKey (Fr p) G) (F : Features) : Decidable (CountsAgree vk F) :=
  inferInstanceAs (Decidable (_ ∧ _))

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
