import Midfall.Reference.Exec.Verifier

/-!
# Midfall.Spec.Schedule: the opening queries and the counts of a key

## Purpose
The definitions of the read schedule that the supported class needs: the opening queries of a key
as far as the key fixes them, the number of point sets, and the two conditions `PointSetsFixed` and
`CountsAgree`. They were in `Midfall/Gen/Plan/Schedule.lean`; they are here so that
`Midfall/Spec/Supported.lean` can state its conditions without the generator. The rest of the
schedule (the reading order of the messages, and the generator's repacking plan) stays there and
imports this file. Layer: the statements (SPEC §3). The names are in the namespace
`Midfall.Reference`, beside those of the verifier they describe, and are the names they had.

Every definition here is a computation on the key, with the Reference verifier's own functions
(`constructIntermediateSets`, `chunkByDegree`, `blindingFactors`, `Permutation.numChunksOf`). That
they describe the ported verifier is proved in `Midfall/Proofs/Algebra/Schedule/`, not claimed here.

## Main definitions
* `Schedule.helperCounts`, `Schedule.permSets`, `Schedule.quotientLimbs`, `Schedule.blinding`,
  `Schedule.fixedEvals`, `Schedule.openedFixedQueries`: numbers that the key fixes.
* `Schedule.queryShape`: **the opening queries**, as far as the key fixes them.
* `Schedule.pointSetsAt`, `Schedule.pointSetCount`: the number of point sets, computed by the
  verifier's own grouping.
* `PointSetsFixed`: the condition under which that number does not depend on the challenge `x`.
* `CountsAgree`: the condition under which the verifier's counts and the generator's are the same.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
The order in which the verifier reads the messages (`Midfall/Gen/Plan/Schedule.lean`).

## References
docs/SPEC.md §2.3, §2.5. Rust at the pin: `proofs/src/plonk/verifier.rs:105-215` (the points),
`:283-439` (the evaluations), `:576-647` (the queries); `proofs/src/poly/kzg/utils.rs:37-133` (the
point sets).
-/

set_option autoImplicit false

namespace Midfall.Reference

open Midfall Midfall.Halo2

namespace Schedule

variable {p : ℕ} [Fact (Nat.Prime p)] {G : Type}

/-! ### The numbers the key fixes -/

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

/-- **The verifier and the generator count alike**, at the three places where they count different
    data of the key.
    * The verifier reads one evaluation per *fixed column* that is no simple selector, the contract
      one per *query* of such a column. They differ when such a column is opened at two rotations,
      or at none; the verifier then fails on every honest proof (it panics at
      `plonk/verifier.rs:410` or `:641`, or it finds the proof too short), while the contract has
      the number the prover writes (`docs/contract-improvements.md`, A5).
    * The verifier reads one evaluation per permutation commitment, the contract one per
      permutation column. Rust's key generation makes the two equal.
    * The verifier takes the number of quotient limbs from the domain, the generator from the
      degree (`cs_degree - 1`, `lowering/protocol/mod.rs:348-352`). Key generation makes the domain
      from the degree it is given (`plonk/keygen.rs:247`) and then rebuilds the gates with `*`,
      which drops a product with the constant zero (`plonk/circuit.rs:1416`, `:2204-2259`), so
      `cs_degree` can end below the domain's degree; the contract then cannot take an honest proof
      (`docs/contract-improvements.md`, A6).

    A computation on the key. -/
def CountsAgree (vk : VerifyingKey (Fr p) G) (F : Features) : Prop :=
  fixedEvals vk = openedFixedQueries vk ∧
    vk.permutation.commitments.size = vk.cs.permutation.columns.size ∧
    quotientLimbs vk F = if F.outerSingleHCommitment then 1 else vk.csDegree - 1

instance (vk : VerifyingKey (Fr p) G) (F : Features) : Decidable (CountsAgree vk F) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Midfall.Reference
