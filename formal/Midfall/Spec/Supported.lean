import Midfall.Gen.Plan.Direct.Condition
import Midfall.Spec.Accumulator

/-!
# Midfall.Spec.Supported: the inputs on which the generator must succeed

## Purpose
The hypothesis of the coverage statement (SPEC §2.4, `coverage`; §11): a condition on the
generator input alone, so that it can be checked before generating. Without coverage every other
statement could be empty, because a generator that always fails satisfies them. Layer: the
statements (SPEC §3). Imported by `Statements.lean`.

**How to read it.** No other statement uses `Supported`: a condition that is too strong makes the
generator refuse more keys, and never makes it print a wrong contract. The conditions are of four
kinds, and each says so:
* *Rust's*: the Rust generator refuses the same keys;
* *true of every key that Rust makes*: `GenInput` is a record of data, and this says that the parts
  of the record belong together;
* *a table's length*: the contract keeps its data at fixed places, and the counts of the key must
  fit;
* *version 1's*: the Lean generator does not do more yet.

No condition says that the generator, its planner or its checker succeeds. But the last one,
`quotient`, cannot be read without the generator: it runs the planner on the key and makes six tests
of the quotient compiler, one gate at a time (`Midfall/Gen/Plan/Quotient/Condition.lean`). For its
sake this file imports the compiler.

**Evidence that the class is not too small** (tests, not proofs): `midfall-corpus --supported`
computes every condition on each recorded circuit and compares with what the generator does.

## Main definitions
* `openingQueries`: the polynomials that the proof opens, each with a rotation.
* `polysOf`, `rotationsOf`, `rotationSets`: the polynomials, the rotations of one polynomial, and
  the different sets of rotations. The opening argument has one point set for each.
* `RotationsApart`: different rotations are different rows.
* `OpeningFits`: no opening occurs twice, and the tables of the opening argument are large enough.
* `AdviceOpened`: every advice column is opened somewhere.
* `PermutationRead`: every column of the permutation argument is read in the current row.
* `GatesRead`, `keySize`: some gate reads an advice cell; the counts of the key, added up.
* `Supported`: **the class.**

## Main statements
None (definitions only). `gen_coverage` (`Midfall/Proofs/Coverage/Main.lean`): the generator
succeeds on the class.

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
That the conditions are necessary: a key outside the class may still be accepted.

## References
SPEC §2.4, §11; `docs/COVERAGE.md` §6 (which refusal needs which condition). Rust, at commit
`33281c58`: `proofs/solidity-verifier/src/builder/api.rs:33-78` (`try_new`), `:85-114`
(`validate_instance_column_shape`); `src/lowering/layout/memory.rs:942-1026` (the tables);
`proofs/src/plonk/verifier.rs:576-647` (the queries); `proofs/src/poly/kzg/utils.rs:37-133` (the
point sets).
-/

set_option autoImplicit false

namespace Midfall.Spec

open Midfall.Halo2 Midfall.Reference Midfall.Assumptions
open Midfall.Gen (keyChecks phaseChallenges)

/-! ### The opening queries -/

/-- An opening query: a polynomial and a rotation. `none` is the linearized polynomial. -/
abbrev OpenQuery := Option CommitSlot × Int

/-- **The opening queries of a key**, in the order of the Reference verifier
    (`Schedule.queryShape`): the advice queries, the committed instance, the permutation products,
    the lookups, the trash arguments, the fixed columns that are no simple selectors, the
    permutation polynomials, and the linearized polynomial. -/
def openingQueries (I : GenInput) : List OpenQuery :=
  (Schedule.queryShape I.vk (Features.of I.render)).map fun q => (q.1, q.2.int)

/-- The polynomials that are opened. -/
def polysOf (Q : List OpenQuery) : Finset (Option CommitSlot) := (Q.map (·.1)).toFinset

/-- The rotations at which the polynomial `s` is opened. -/
def rotationsOf (Q : List OpenQuery) (s : Option CommitSlot) : Finset Int :=
  ((Q.filter fun q => q.1 = s).map (·.2)).toFinset

/-- **The different sets of rotations**: one for each polynomial, equal ones counted once. These are
    the point sets of the opening argument. -/
def rotationSets (Q : List OpenQuery) : Finset (Finset Int) := (polysOf Q).image (rotationsOf Q)

/-- **Different rotations are different rows**: two rotations of the queries that are equal modulo
    the number of rows, `2^k`, are the same rotation. -/
def RotationsApart (k : Nat) (Q : List OpenQuery) : Prop :=
  ∀ a ∈ Q, ∀ b ∈ Q, (2 ^ k : Int) ∣ a.2 - b.2 → a.2 = b.2

instance (k : Nat) (Q : List OpenQuery) : Decidable (RotationsApart k Q) :=
  inferInstanceAs (Decidable (∀ a ∈ Q, ∀ b ∈ Q, _))

/-- **The opening argument fits the contract.** The five numbers are the rooms of its tables in
    memory (`Window`, and the eight tables that the memory map names). -/
structure OpeningFits (Q : List OpenQuery) : Prop where
  /-- No polynomial is opened twice at the same rotation. -/
  once : Q.Nodup
  /-- At most 28 different rotations. -/
  rotations : (Q.map (·.2)).toFinset.card ≤ 28
  /-- At most 8 different sets of rotations. -/
  sets : (rotationSets Q).card ≤ 8
  /-- These sets have at most 56 members together. -/
  evals : ∑ R ∈ rotationSets Q, R.card ≤ 56
  /-- At most 65 polynomials are opened at the same set of rotations. -/
  polys : ∀ R ∈ rotationSets Q, ((polysOf Q).filter fun s => rotationsOf Q s = R).card ≤ 65

instance (Q : List OpenQuery) : Decidable (OpeningFits Q) :=
  decidable_of_iff (Q.Nodup ∧ (Q.map (·.2)).toFinset.card ≤ 28 ∧ (rotationSets Q).card ≤ 8 ∧
      ∑ R ∈ rotationSets Q, R.card ≤ 56 ∧
      ∀ R ∈ rotationSets Q, ((polysOf Q).filter fun s => rotationsOf Q s = R).card ≤ 65)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- **Every advice column is opened**: it has an advice query, at some rotation. The contract checks
    a commitment only when it uses it, so a column that is never opened would be accepted
    unchecked. -/
def AdviceOpened {F : Type} (cs : ConstraintSystem F) : Prop :=
  ∀ c < cs.numAdviceColumns, ∃ q ∈ cs.adviceQueries.toList, q.1.index = c

instance {F : Type} (cs : ConstraintSystem F) : Decidable (AdviceOpened cs) :=
  inferInstanceAs (Decidable (∀ c < cs.numAdviceColumns, _))

/-- The queries of a kind of column. -/
def queriesOf {F : Type} (cs : ConstraintSystem F) : Any → List (Column × Rotation)
  | .advice _ => cs.adviceQueries.toList
  | .fixed => cs.fixedQueries.toList
  | .instance => cs.instanceQueries.toList

/-- **Every column in the permutation argument is read in the current row**: it has a query at
    rotation 0, so the proof has its evaluation there. -/
def PermutationRead {F : Type} (cs : ConstraintSystem F) : Prop :=
  ∀ c ∈ cs.permutation.columns.toList,
    (queriesOf cs c.columnType).any (· == (c, Rotation.cur)) = true

instance {F : Type} (cs : ConstraintSystem F) : Decidable (PermutationRead cs) :=
  inferInstanceAs (Decidable (∀ c ∈ cs.permutation.columns.toList, _))

/-! ### The size of the key -/

/-- **The polynomial reads an advice cell**: one of its leaves is a query of an advice column. -/
def _root_.Midfall.Halo2.Expression.readsAdvice {F : Type} : Expression F → Bool
  | .advice _ => true
  | .negated a | .scaled a _ => a.readsAdvice
  | .sum a b | .product a b => a.readsAdvice || b.readsAdvice
  | _ => false

/-- **Some gate polynomial reads an advice cell.** -/
def gatesReadAdvice {F : Type} (cs : ConstraintSystem F) : Bool :=
  cs.gates.toList.any fun g => g.polys.toList.any Expression.readsAdvice

/-- **If there is a gate polynomial, one of them reads an advice cell.** A key that fails this has
    gate polynomials over fixed columns, challenges and constants only, which constrain nothing that
    a prover chooses. A gate whose polynomials all moved to a trash argument has none left. -/
def GatesRead {F : Type} (cs : ConstraintSystem F) : Prop :=
  (∀ g ∈ cs.gates.toList, g.polys.size = 0) ∨ gatesReadAdvice cs = true

instance {F : Type} (cs : ConstraintSystem F) : Decidable (GatesRead cs) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The numbers of gate polynomials, of columns in the permutation argument, of lookups, of input
    expressions of all lookups, and of trash arguments, added up. -/
def keyTerms {F : Type} (cs : ConstraintSystem F) : Nat :=
  (cs.gates.toList.map (·.polys.size)).sum + cs.permutation.columns.size + cs.lookups.size +
    (cs.lookups.toList.map (·.inputExpressions.size)).sum + cs.trashcans.size

/-- **The size of a key: all its counts, added up.** To the counts of `keyTerms` it adds the advice
    columns, the fixed columns, the challenges, the queries of the three kinds, and the degree. -/
def keySize {p : ℕ} [Fact (Nat.Prime p)] {G : Type} (vk : VerifyingKey (Fr p) G) : Nat :=
  keyTerms vk.cs + vk.cs.numAdviceColumns + vk.cs.numFixedColumns + vk.cs.numChallenges +
    vk.cs.adviceQueries.size + vk.cs.fixedQueries.size + vk.cs.instanceQueries.size + vk.csDegree

/-! ### The class -/

/-- **The generator input is in the supported class** (SPEC §2.4, `coverage`). Each field says of
    which kind it is; see the module docstring. -/
structure Supported (I : GenInput) : Prop where
  /-- The options are version 1's: separate key contract, inline quotient, no diagnostics.
      Truncated challenges and the layout mode are free. (Version 1's.) -/
  inV1 : I.render.inV1 = true
  /-- The key has at least one advice column. (Rust's: `builder/api.rs:38-40`,
      `NoAdviceColumns`.) -/
  advice : 0 < I.vk.cs.numAdviceColumns
  /-- The key has exactly two instance columns: the committed one and the one of the public inputs.
      (Rust's: `builder/api.rs:85-114`, `UnsupportedInstanceColumnShape`.) -/
  instanceColumns : I.vk.cs.numInstanceColumns = 2
  /-- Every instance query is at the current row. (Rust's: `builder/api.rs:57-67`,
      `RotatedInstanceQuery`.) -/
  instanceQueriesCur : ∀ q ∈ I.vk.cs.instanceQueries.toList, q.2.int = 0
  /-- The accumulator encoding, if there is one, fits the public inputs and the key. (Rust's:
      `builder/api.rs:49-56`.) -/
  accumulator : ∀ enc, I.config.accumulator = some enc →
    AccSupported enc I.ni I.vk.fixedCommitments.size I.vk.permutation.commitments.size
  /-- The accumulator's payload ends the public inputs: there are no scalars for fixed bases.
      (Version 1's, PLAN §3 decision 81. The Rust generator accepts one scalar for each fixed base.
      The contract skips the bases whose scalar is 0, so the place of the next one in memory depends
      on the proof, which the annotations of the code cannot say yet.) -/
  accNoTail : ∀ enc, I.config.accumulator = some enc → I.ni = enc.offset + accPayloadWords enc.kind
  /-- The parts of the key fit together: the named tests of `keyChecks` (numbers of commitments,
      columns and phases; sizes of the encoded points; indices of the queries). (True of every key
      that Rust makes for a circuit with a fixed column or a permutation column; without either the
      key has no commitment, and is refused.) -/
  keyShape : ∀ c ∈ keyChecks I, c.2 = true
  /-- `ω` has order exactly `2^k`, `ω⁻¹` is its inverse, and the barycentric weight is `1 / 2^k`.
      (True of every key that Rust makes; the generator checks it with `k` squarings, so that the
      algebra need not assume it.) -/
  domain : orderExactly I.vk.domain.omega (2 ^ I.vk.domain.k) ∧
    I.vk.domain.omega * I.vk.domain.omegaInv = 1 ∧
    I.vk.domain.barycentricWeight * ((2 ^ I.vk.domain.k : ℕ) : Fr r) = 1
  /-- The phase of every challenge has an advice column. (True of every key that Rust makes. For
      another key the Rust generator and the Rust verifier would squeeze different challenges.) -/
  challengePhase : ∀ ph ∈ I.vk.cs.challengePhase.toList, ph.val < I.vk.cs.phases.length
  /-- Every column of the permutation argument is read in the current row. (True of every key that
      Rust makes: `enable_equality` adds the query.) -/
  permutation : PermutationRead I.vk.cs
  /-- The recorded degree is that of the constraints. (True of every key that Rust makes.) -/
  degree : I.vk.cs.degree.toOption = some I.vk.csDegree
  /-- The inputs of every lookup can be cut into chunks. (Rust's: it panics otherwise,
      `plonk/logup.rs:237`, `:329`.) -/
  lookups : ∀ l ∈ I.vk.cs.lookups.toList, (l.chunkByDegree I.vk.csDegree).toOption.isSome = true
  /-- The blinding rows can be counted. (Rust's: it panics otherwise, `plonk/circuit.rs:2510`.) -/
  blinding : I.vk.cs.blindingFactors.toOption.isSome = true
  /-- The Rust verifier and the contract count the messages of a proof alike. (Not Rust's: the Rust
      generator accepts a key with a fixed column that is opened at two rotations. The Rust
      verifier then panics on every honest proof, so there is nothing for the contract to agree
      with; `docs/contract-improvements.md`, A5. `ethereum-signature` is such a circuit.) -/
  counts : CountsAgree I.vk (Features.of I.render)
  /-- Different rotations of the opening queries are different rows: they are not equal modulo
      `2^k`. (Not Rust's. It fails only for a circuit whose rotations are as long as its table.) -/
  rotations : RotationsApart I.vk.domain.k (openingQueries I)
  /-- The opening argument fits the contract. (A table's length: Rust's limits, and at most 8 point
      sets. That no polynomial is opened twice at one rotation is not Rust's; the Rust verifier
      rejects every proof for such a key.) -/
  opening : OpeningFits (openingQueries I)
  /-- Every advice column is opened at some rotation. (Rust's: the contract would never look at the
      commitment, `lowering/protocol/mod.rs:785-797`.) -/
  adviceOpened : AdviceOpened I.vk.cs
  /-- The number of point sets does not depend on the challenge `x`. (Not Rust's. It holds for every
      key with a permutation argument or a lookup.) -/
  pointSetsFixed : PointSetsFixed I.vk (Features.of I.render)
  /-- The table of the Lagrange section fits: the public inputs (counted as one if there are none)
      and the blinding factors are at most 173 together. (A table's length. Not Rust's: the Rust
      generator prints a contract whose table runs into other data; finding F1.) -/
  lagrange : ∃ b, I.vk.cs.blindingFactors.toOption = some b ∧ max I.ni 1 + b + 2 ≤ 175
  /-- What the transcript absorbs before its first challenge fits its buffer: there are at most 67
      public inputs, or all advice columns are in one phase, or a challenge follows the first phase.
      (A table's length. Not Rust's: finding F38.) -/
  firstRun : I.ni ≤ 67 ∨ I.vk.cs.phases.length ≤ 1 ∨ phaseChallenges I.vk.cs ⟨0⟩ ≠ []
  /-- If there are gate polynomials, one of them reads an advice cell. (Version 1's: the proof that
      memory is small needs it. A key without it has gates that constrain nothing that a prover
      chooses.) -/
  gateReads : GatesRead I.vk.cs
  /-- The counts of the key add up to at most `2^15`. (Version 1's: with `gateReads` it gives that
      memory ends below `2^32`. The recorded circuits are far below it.) -/
  size : keySize I.vk ≤ 2 ^ 15
  /-- The quotient compiler that the input asks for accepts the gates, lookups and trash arguments:
      the six tests of `QuotientOk` for the interpreter, the four of `DirectOk` for the direct
      quotient. (Version 1's. The interpreter: some of its instructions are not proved, and are
      refused. The direct quotient: every polynomial can be read, and its tables are small.) -/
  quotient : Gen.QuotientSupported I

end Midfall.Spec
