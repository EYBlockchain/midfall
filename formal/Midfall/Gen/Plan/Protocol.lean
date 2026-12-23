import Midfall.Gen.MemoryMap
import Midfall.Gen.Plan.Quotient.Fold
import Midfall.Gen.Plan.Schedule
import Midfall.Spec.Accumulator

/-!
# Midfall.Gen.Plan.Protocol: what the key says about the proof

## Purpose
The first step of the planner: from the verifying key and the configuration (`GenInput`) to the
lists that describe a proof. Which commitments it has and in which order, which evaluations, which
polynomial is opened at which rotation. Nothing here is an address. Layer 3 (`Gen`) of SPEC §5.3.

The *kinds* of the messages in reading order (point or scalar), their number up to the last
evaluation, and the opening queries are those of `Midfall.Gen.Plan.Schedule`: `schedule`,
`scheduleCut` and `Schedule.queryShape`. They are proved to be what the Reference verifier reads.
This file adds the *names*: which commitment and which evaluation is at which position.

`ProtocolPlan.ofKey` reads the lists off a key and never fails; `ProtocolPlan.of` first makes the
checks. A key is refused with one named error for each reason, and one `if` for each error.

## Main definitions
* `PlanError`: why a key is refused, for the whole planner. `ProofPoint`: a point of the proof.
* `ProtocolPlan`, `ProtocolPlan.ofKey`: the lists read off the key.
* `ProtocolPlan.commitments`, `ProtocolPlan.points`: the points in the order they are read.
* `ProtocolPlan.evals`, `ProtocolPlan.evalIndex`: the evaluations in the order they are read, and
  the position of one of them. This is what the quotient's planner needs too.
* `ProtocolPlan.rotations`: the different rotations.
* `keyChecks`, `domainOk`, `permQueried`, `lagrangeWords`, `rotationsDiffer`: the checks that need
  more than a comparison.
* `checkInput`, `checkCounts`, `ProtocolPlan.of`: the checks, and the plan or the reason why there
  is none.

## Main statements
None (definitions only), except the instance that makes `AccSupported` decidable.

## Proof strategy
Not applicable.

## Assumptions
None. Which refusals are the Rust generator's own and which are added here is said at each
constructor of `PlanError`.

**The order of the opening queries is the Reference verifier's** (`plonk/verifier.rs:576-647`), not
the Rust generator's (`mod.rs:494-551`). They differ in one place: the queries of the permutation
products at the last usable row come after those at the two other rows of *all* sets in the
verifier, and after those of *the same* set in the generator. The point sets, and the order of the
commitments in them, are the same for both; the test compares them. With the verifier's order
nothing is left to prove about it. The order of the evaluations is the same in both.

## Not covered
* The options outside version 1: `outer-fewer-point-sets` (dummy queries) and
  `outer-single-h-commitment` (one quotient commitment). `inV1` excludes them.
* Most tests of `validate` (`mod.rs:685-910`) compare two counts that the Rust generator computes in
  two ways. Here each list is computed once, so only two of them are left: the number of simple
  selectors (`keyChecks`) and the advice columns that are never opened (`uncoveredPoint`). That each
  opening query has its evaluation in `evals` is tested on the corpus, not proved.

## References
`proofs/solidity-verifier/src/lowering/protocol/mod.rs` at the pin `33281c58`: 318-622
(`from_constraint_system`), 685-910 (`validate`); `src/builder/api.rs:33-114` (`try_new`).
SPEC §9.1; `docs/SKELETON.md` §5 (task P1), §6; PLAN §3 decisions 37, 65.
-/
set_option autoImplicit false

namespace Midfall.Gen
open Midfall.Halo2 Midfall.Spec Midfall.Reference

/-! ### The points of a proof, and the reasons for a refusal -/

/-- **A point of the proof.** -/
inductive ProofPoint
  /-- A commitment with a name in the verifier (`CommitSlot`). -/
  | com (slot : CommitSlot)
  /-- A limb of the quotient's commitment. -/
  | limb (i : Nat)
  /-- The commitment to `f` of the opening argument. -/
  | fCom
  /-- The proof of the last opening. -/
  | pi
  deriving DecidableEq, Repr

/-- **Why the planner refuses a key.** "Rust" says that the Rust generator refuses the same keys,
    with the lines; "added" that this refusal is only here. -/
inductive PlanError
  /-- The options are not version 1's (added: the other options have no Lean generator). -/
  | profile
  /-- No advice column (Rust, `builder/api.rs:38-40`). -/
  | noAdvice
  /-- Not one committed and one public instance column (Rust, `builder/api.rs:85-114`). -/
  | instanceColumns
  /-- An instance column is read in another row (Rust, `builder/api.rs:57-67`). -/
  | rotatedInstance
  /-- The accumulator's encoding does not fit the public inputs or the key (Rust,
      `api.rs:166-239`). -/
  | accumulator
  /-- The accumulator has scalars for fixed bases (added; PLAN §3 decision 81). The
      contract leaves out a base whose scalar is 0, so the place of the next one depends on the
      scalars before it, and the annotations of the code cannot say that. Only `Plan.build` refuses
      such a key: `Plan.of` accepts it, so that the text can still be compared with Rust's. -/
  | accumulatorTail
  /-- Two parts of the key that must agree do not (added; `what` is the name in `keyChecks`). In
      Rust these are true by construction, or an index out of range stops the generator. -/
  | keyShape (what : String)
  /-- The degree recorded in the key is not that of its constraints (added; Rust recomputes it). -/
  | degree
  /-- `ω` has not order `2^k`, or `ω⁻¹` is not its inverse, or the key's barycentric weight is not
      `1 / 2^k` (added, PLAN §3 decisions 37 and 90). -/
  | domain
  /-- A challenge belongs to a phase after the last one with an advice column (added). The Rust
      generator would squeeze it, the Rust verifier would not (`plonk/circuit.rs:2435-2441`). -/
  | challengePhase
  /-- A column of the permutation argument is not queried in the current row (added, PLAN §3
      decision 90). The Rust verifier panics on every proof for such a key
      (`plonk/circuit.rs:2067-2109`); a key that Rust makes has the query (`enable_equality`). -/
  | permutationQuery
  /-- The table of the Lagrange block would run into the next words in use (added;
      `docs/contract-improvements.md`, F1): `words` is what it needs. -/
  | lagrangeTable (words : Nat)
  /-- Lookup `l` cannot be cut into chunks (Rust panics, `plonk/logup.rs:237`, `:329`). -/
  | lookupChunks (l : Nat)
  /-- More blinding rows than a rotation can count (Rust panics, `plonk/circuit.rs:2510`). -/
  | blindingFactors
  /-- The Rust verifier and the generated contract would count the messages differently
      (`CountsAgree`; added). Three cases occur. A fixed column opened at two rotations, or at
      none: the verifier reads one evaluation for the column (`plonk/verifier.rs:398-401`), the
      prover writes one for each query (`plonk/prover.rs:861-876`), and the verifier fails on every
      honest proof (`docs/contract-improvements.md`, A5). A key whose degree is below its domain's:
      the contract counts one quotient limb too few (A6). Such keys are outside version 1. -/
  | countsAgree
  /-- Two different rotations are the same modulo the number of rows (`rotationsDiffer`; added).
      The generator finds an evaluation by its polynomial and its rotation, the verifier by its
      polynomial and its point. -/
  | rotationsMeet
  /-- One polynomial is opened twice at one rotation (added). The Rust verifier rejects every proof
      for such a key (`poly/kzg/utils.rs:54-58`). -/
  | duplicateQuery
  /-- For the challenge `x = 0` the number of point sets would be another one (`PointSetsFixed`;
      added). -/
  | pointSetsFixed
  /-- A table of the opening argument is longer than its place in memory (Rust,
      `layout/memory.rs:942-1026`). -/
  | window (w : Window) (need : Nat)
  /-- A point of the proof is not an input of any precompile call (Rust,
      `kzg/mod.rs:602`, `protocol/mod.rs:785-797`). -/
  | uncoveredPoint (p : ProofPoint)
  deriving DecidableEq, Repr

/-! ### The plan -/

/-- **The lists read off a key.** Columns are column numbers; a query is a column and a
    rotation. -/
structure ProtocolPlan where
  /-- The domain has `2^k` rows. -/
  k : Nat
  /-- The advice columns of each phase, in the order of the columns. The concatenation is the order
      of the advice commitments (`remapping`, `mod.rs:374-400`). -/
  advicePhases : List (List Nat)
  /-- The challenges of each phase; the concatenation is their order in memory. -/
  challengePhases : List (List Nat)
  /-- For each lookup, the number of its helper polynomials (`lookup_chunks`, `mod.rs:341-345`). -/
  helpers : List Nat
  /-- The number of fixed columns, those of simple selectors included (`num_fixeds`,
      `mod.rs:329`). -/
  fixedColumns : Nat
  /-- The number of columns in the permutation argument (`permutation_columns`, `mod.rs:330`). -/
  permColumns : Nat
  /-- The number of permutation products (`num_permutation_zs`, `mod.rs:331-339`). -/
  permSets : Nat
  /-- The number of trash arguments (`num_trashcans`, `mod.rs:347`). -/
  trash : Nat
  /-- The number of limbs of the quotient's commitment (`num_quotients`, `mod.rs:348-352`). -/
  limbs : Nat
  /-- The fixed columns that hold a simple selector (`simple_selector_cols`, `mod.rs:372-373`). -/
  selectors : List Nat
  /-- The last usable row is row `-rotationLast` (`rotation_last`, `mod.rs:402`). -/
  rotationLast : Nat
  /-- The queries of the committed instance column (`mod.rs:436-442`). -/
  instanceQueries : List (Nat × Int)
  /-- The advice queries (`mod.rs:443`). -/
  adviceQueries : List (Nat × Int)
  /-- The queries of the fixed columns that hold no simple selector (`mod.rs:446-453`). -/
  fixedQueries : List (Nat × Int)
  /-- The opening queries, in the Reference verifier's order (`Schedule.queryShape`): each a
      polynomial and a rotation; `none` is the linearized polynomial. -/
  queries : List (Option CommitSlot × Int)
  deriving Repr

namespace ProtocolPlan

variable (P : ProtocolPlan)

/-! ### The messages of a proof, in reading order -/

/-- The helpers and the running sum of each lookup, from lookup number `l` on. -/
def lookupComs : Nat → List Nat → List CommitSlot
  | _, [] => []
  | l, n :: ns =>
      (List.range n).map (CommitSlot.lookupHelper 0 l) ++ [.lookupAcc 0 l] ++ lookupComs (l + 1) ns

/-- **The commitments before the quotient's limbs, in the order they are read** (`mod.rs:404-427`):
    advice, lookup multiplicities, permutation products, for each lookup its helpers and its running
    sum, trash. -/
def commitments : List CommitSlot :=
  P.advicePhases.flatten.map (CommitSlot.advice 0) ++
  (List.range P.helpers.length).map (CommitSlot.lookupM 0) ++
  (List.range P.permSets).map (CommitSlot.permProduct 0) ++
  lookupComs 0 P.helpers ++
  (List.range P.trash).map (CommitSlot.trash 0)

/-- **The points of the proof, in the order they are read**: the commitments, the quotient's limbs,
    and the two points of the opening argument (`mod.rs:404-431`, `abi/proof.rs:201-227`). -/
def points : List ProofPoint :=
  P.commitments.map .com ++ (List.range P.limbs).map .limb ++ [.fCom, .pi]

/-- The evaluations of the permutation products from number `i` on, `n` of them: at the row, at the
    next row, and, except for the last product, at the last usable row (`mod.rs:463-479`). -/
def permEvals : Nat → Nat → List (CommitSlot × Int)
  | _, 0 => []
  | i, n + 1 =>
      [(.permProduct 0 i, 0), (.permProduct 0 i, 1)] ++
        (if n = 0 then [] else [(.permProduct 0 i, -(P.rotationLast : Int))]) ++ permEvals (i + 1) n

/-- The evaluations of the lookups from number `l` on (`mod.rs:480-491`): multiplicities, helpers,
    the running sum at the row and at the next one. -/
def lookupEvals : Nat → List Nat → List (CommitSlot × Int)
  | _, [] => []
  | l, n :: ns =>
      [(.lookupM 0 l, 0)] ++ (List.range n).map (fun j => (.lookupHelper 0 l j, 0)) ++
        [(.lookupAcc 0 l, 0), (.lookupAcc 0 l, 1)] ++ lookupEvals (l + 1) ns

/-- **The evaluations in the order they are read** (`mod.rs:433-492`), each as a polynomial and a
    rotation: committed instance, advice, fixed, the permutation's columns, its products, the
    lookups, trash. -/
def evals : List (CommitSlot × Int) :=
  P.instanceQueries.map (fun q => (.instance_ 0 q.1, q.2)) ++
  P.adviceQueries.map (fun q => (.advice 0 q.1, q.2)) ++
  P.fixedQueries.map (fun q => (.fixed q.1, q.2)) ++
  (List.range P.permColumns).map (fun i => (.sigma i, 0)) ++
  P.permEvals 0 P.permSets ++
  lookupEvals 0 P.helpers ++
  (List.range P.trash).map (fun i => (.trash 0 i, 0))

/-- **The position of an evaluation in the proof**: of the polynomial `s` at the rotation `rot`. The
    generated verifier keeps evaluation `i` in word `i` after `REVERSED_EVALS_MPTR`
    (`encoding/mod.rs:435-437`). -/
def evalIndex (s : CommitSlot) (rot : Int) : Option Nat := P.evals.idxOf? (s, rot)

/-- The different rotations, in the order in which the queries first use them. -/
def rotations : List Int := (P.queries.map (·.2)).eraseDups

end ProtocolPlan

/-! ### The checks -/

/-- Which accumulator encodings fit is decidable: the only case distinction is on the kind. -/
instance (enc : AccumulatorEncoding) (ni nFixed nPerm : Nat) :
    Decidable (AccSupported enc ni nFixed nPerm) := by
  unfold AccSupported
  cases enc.kind <;> infer_instance

/-- **What two parts of a key must agree on**, each with a name (`PlanError.keyShape`). The two
    sizes in bytes make sure that every point fills its place in the key contract. The last one: the
    interpreter reads its program in whole words, so something must follow the program in the key
    contract, and that is a commitment. -/
def keyChecks (I : GenInput) : List (String × Bool) :=
  let cs := I.vk.cs
  let inside (qs : Array (Column × Rotation)) (n : Nat) := qs.all fun q => q.1.index < n
  [ ("number of rows", I.vk.domain.n = 2 ^ I.vk.domain.k),
    ("fixed commitments", I.vk.fixedCommitments.size = cs.numFixedColumns),
    ("size of a commitment",
      I.vk.fixedCommitments.all (·.size = g1Bytes) &&
        I.vk.permutation.commitments.all (·.size = g1Bytes)),
    ("size of an SRS point", I.srs.g2.size = 2 * g1Bytes ∧ I.srs.sG2.size = 2 * g1Bytes),
    ("advice phases", cs.adviceColumnPhase.size = cs.numAdviceColumns),
    ("challenge phases", cs.challengePhase.size = cs.numChallenges),
    ("simple selectors", cs.numSimpleSelectors = (Quotient.selectorCols cs).length),
    ("advice queries", inside cs.adviceQueries cs.numAdviceColumns),
    ("instance queries", inside cs.instanceQueries cs.numInstanceColumns),
    ("fixed queries", inside cs.fixedQueries cs.numFixedColumns),
    ("no commitment", 0 < (I.vk.fixedCommitments ++ I.vk.permutation.commitments).size) ]

/-- **`ω` has order `2^k`, `ω⁻¹` is its inverse, and the barycentric weight is `1 / 2^k`.** The
    order is checked with `k` squarings: `ω^(2^k)` is 1 and, unless `k = 0`, `ω^(2^(k-1))` is not
    (`orderExactly_twoPow`). The Rust verifier takes the weight from the key; the contract computes
    `1 / 2^k` itself. -/
def domainOk {F : Type} [Field F] [DecidableEq F] (d : EvaluationDomain F) : Bool :=
  let sq := fun i => EvaluationDomain.new.repeatSquare i d.omega
  decide (sq d.k = 1) && (d.k == 0 || decide (sq (d.k - 1) ≠ 1)) &&
    decide (d.omega * d.omegaInv = 1) && decide (d.barycentricWeight * ((2 ^ d.k : ℕ) : F) = 1)

/-- **Every column of the permutation argument is queried in the current row**, so that the proof
    has its evaluation there. -/
def permQueried {F : Type} (cs : ConstraintSystem F) : Bool :=
  cs.permutation.columns.all fun c => (cs.getAnyQueryIndex c .cur).toOption.isSome

/-- The words that the table of the Lagrange block has in memory: from the slot of `x^n` up to the
    next window in use. -/
def lagrangeRoom : Nat := Window.qEvalCptr.word - ThetaSlot.xN.word

/-- The words that the table of the Lagrange block needs: one for each public input (one also when
    there is none), one for each row from the last usable one on, and one for `x^n - 1`
    (`LagrangePlan.den`, `Lagrange.yul:19-33`). -/
def lagrangeWords {p : ℕ} [Fact (Nat.Prime p)] {G : Type} (vk : VerifyingKey (Fr p) G)
    (ni : Nat) : Nat := max ni 1 + (Schedule.blinding vk + 1) + 1

/-- **Different rotations are different rows**: no two of them are equal modulo `2^k`. -/
def rotationsDiffer (P : ProtocolPlan) : Bool :=
  (P.rotations.map (· % (2 ^ P.k : Int))).Nodup

/-! ### The plan of a key -/

/-- The challenges of a phase, in the order of their declaration (`mod.rs:374-400`). -/
def phaseChallenges {F : Type} (cs : ConstraintSystem F) (ph : Phase) : List Nat :=
  (List.range cs.numChallenges).filter fun i => (cs.challengePhase[i]?.map (·.val)) == some ph.val

/-- The queries of a kind as pairs of numbers. -/
def queryKeys (qs : Array (Column × Rotation)) : List (Nat × Int) :=
  qs.toList.map fun q => (q.1.index, q.2.int)

/-- **The lists of a key**, for the features `F` of the Reference verifier. -/
def ProtocolPlan.ofKey {p : ℕ} [Fact (Nat.Prime p)] {G : Type} (vk : VerifyingKey (Fr p) G)
    (F : Features) : ProtocolPlan :=
  let cs := vk.cs
  { k := vk.domain.k
    advicePhases := cs.phases.map (Schedule.phaseColumns cs)
    challengePhases := cs.phases.map (phaseChallenges cs)
    helpers := Schedule.helperCounts vk
    fixedColumns := cs.numFixedColumns
    permColumns := cs.permutation.columns.size
    permSets := Schedule.permSets vk
    trash := cs.trashcans.size
    limbs := Schedule.quotientLimbs vk F
    selectors := Quotient.selectorCols cs
    rotationLast := Schedule.blinding vk + 1
    instanceQueries := (queryKeys cs.instanceQueries).filter fun q =>
      q.1 < Schedule.committedColumns F
    adviceQueries := queryKeys cs.adviceQueries
    fixedQueries := (queryKeys cs.fixedQueries).filter fun q => !cs.hasSimpleSelectorCol q.1
    queries := (Schedule.queryShape vk F).map fun q => (q.1, q.2.int) }

/-- **The checks of the input**: the options, and whether the parts of the key fit together. -/
def checkInput (I : GenInput) : Except PlanError Unit := do
  let cs := I.vk.cs
  if I.render.inV1 = false then throw .profile
  if cs.numAdviceColumns = 0 then throw .noAdvice
  if cs.numInstanceColumns ≠ 2 then throw .instanceColumns
  if cs.instanceQueries.any (·.2.int ≠ 0) then throw .rotatedInstance
  if ¬ ∀ enc ∈ I.config.accumulator, AccSupported enc I.ni I.vk.fixedCommitments.size
      I.vk.permutation.commitments.size then throw .accumulator
  if let some (what, _) := (keyChecks I).find? (!·.2) then throw (.keyShape what)
  if domainOk I.vk.domain = false then throw .domain
  if cs.challengePhase.any (fun ph => ¬ ph.val < cs.phases.length) then throw .challengePhase
  if permQueried cs = false then throw .permutationQuery
  if lagrangeRoom < lagrangeWords I.vk I.ni then throw (.lagrangeTable (lagrangeWords I.vk I.ni))

/-- **The checks of the counts**: each number that the lists of a key are made from exists, and the
    verifier has the same. -/
def checkCounts {p : ℕ} [Fact (Nat.Prime p)] {G : Type} (vk : VerifyingKey (Fr p) G)
    (F : Features) : Except PlanError Unit := do
  let cs := vk.cs
  if cs.degree.toOption ≠ some vk.csDegree then throw .degree
  if let some l := cs.lookups.toList.findIdx? fun l =>
    (l.chunkByDegree vk.csDegree).toOption.isNone then throw (.lookupChunks l)
  if cs.blindingFactors.toOption = none then throw .blindingFactors
  if ¬ CountsAgree vk F then throw .countsAgree

/-- **The plan of a key, or why there is none.** -/
def ProtocolPlan.of (I : GenInput) : Except PlanError ProtocolPlan := do
  let F := Features.of I.render
  checkInput I
  checkCounts I.vk F
  let P := ProtocolPlan.ofKey I.vk F
  if rotationsDiffer P = false then throw .rotationsMeet
  return P

end Midfall.Gen
