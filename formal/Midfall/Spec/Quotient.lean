import Midfall.Spec.Input

/-!
# Midfall.Spec.Quotient: what the quotient needs of the constraint system

## Purpose
The conditions of the supported class on the polynomials from which the contract computes the
quotient: the gate polynomials, and the selectors, inputs and tables of the lookups and the trash
arguments. They are conditions on the constraint system alone: a reader checks them by looking at
the expressions, without running the generator. Layer: the statements (SPEC §3). Imported by
`Spec/Supported.lean`, whose field `quotient` they are.

What the interpreter's compiler needs beyond them is not a condition on the expressions, and is the
field `compiler` of `Supported`; its docstring says why. So are the conditions on the gate
polynomials that the interpreter's program holds (a simple selector, proved instructions): which
ones it holds, a gas heuristic chooses.

## Main definitions
* `maxBuckets`: a number of the interpreter, with its source.
* `namesQuery`: a query's index names the key's query of its column and rotation.
* `Expression.readable`: an expression has no virtual selector, and every query and challenge in
  it is one that the key declares.
* `quotientPolys`: the polynomials of the quotient. `firstSimple`, `simpleSelectorColumns`: a
  gate's selector, and the columns of the selectors.
* `QuotientReadable`: **the condition**, three fields.

## Main statements
None (definitions only). `Midfall/Proofs/Coverage/Sections/QuotientInput.lean` proves that it and
the field `compiler` give the generator's own condition on the quotient (`quotientSupported_of`).

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
That the conditions are necessary.

## References
SPEC §2.4. Rust, at commit `33281c58`: in `proofs/solidity-verifier`,
`src/lowering/quotient_numerator/vm/mod.rs:1144-1147` (the buckets), `:2338-2430` (how a query is
read); `proofs/src/plonk/circuit.rs:852-899` (`query_cells`, which fills in the indices of the
queries).
-/

set_option autoImplicit false

namespace Midfall.Spec

open Midfall.Halo2

/-! ### A number of the interpreter -/

/-- **The largest number of simple selectors for the interpreter**: an instruction names the
    accumulator of a selector with one byte, so there are 256 of them. (Rust's: an `assert`,
    `vm/mod.rs:1144-1147`.) -/
def maxBuckets : Nat := 256

/-! ### Expressions that can be read -/

/-- **The query's index names the key's query of its column and rotation**: `idx` is a position in
    the key's list `qs` of the queries of its kind, and the query there is of the column `col` at
    the rotation `rot`. The Reference verifier reads the evaluation by its position, the generator
    by its column and rotation; the two read the same evaluation because of this. -/
def namesQuery (qs : Array (Column × Rotation)) (idx : Option Nat) (col : Nat) (rot : Rotation) :
    Bool :=
  match idx with
  | none => false
  | some i => match qs[i]? with
    | some q => q.1.index == col && q.2.int == rot.int
    | none => false

/-- **The expression can be read**: it has no virtual selector (a selector that was not turned into
    a fixed column), each query of a column in it names the key's query (`namesQuery`), and each
    challenge in it is one that the key declares. -/
def _root_.Midfall.Halo2.Expression.readable {F : Type} (cs : ConstraintSystem F) :
    Expression F → Bool
  | .constant _ => true
  | .selector _ => false
  | .fixed q => namesQuery cs.fixedQueries q.index q.columnIndex q.rotation
  | .advice q => namesQuery cs.adviceQueries q.index q.columnIndex q.rotation
  | .instance q => namesQuery cs.instanceQueries q.index q.columnIndex q.rotation
  | .challenge c => decide (c.index < cs.numChallenges)
  | .negated a | .scaled a _ => a.readable cs
  | .sum a b | .product a b => a.readable cs && b.readable cs

/-- **The polynomials of the quotient**: the gate polynomials; of each lookup its selector, its
    input expressions and its table expressions; of each trash argument its selector and its
    constraint expressions. -/
def quotientPolys {F : Type} (cs : ConstraintSystem F) : List (Expression F) :=
  cs.gates.toList.flatMap (·.polys.toList) ++
  cs.lookups.toList.flatMap (fun l =>
    l.selector :: l.inputExpressions.toList.flatMap (·.toList) ++ l.tableExpressions.toList) ++
  cs.trashcans.toList.flatMap fun t => t.selector :: t.constraintExpressions.toList

/-! ### The selectors of the gates -/

/-- **The selector of a gate**: the first simple selector that it queries, if there is one. The
    gate's polynomials are multiplied by it. -/
def firstSimple {F : Type} (g : Gate F) : Option Selector :=
  g.queriedSelectors.toList.find? (·.isSimple)

/-- **The fixed columns that hold a simple selector**, in increasing order. -/
def simpleSelectorColumns {F : Type} (cs : ConstraintSystem F) : List Nat :=
  (List.range cs.numFixedColumns).filter cs.hasSimpleSelectorCol

/-! ### The condition -/

/-- **The quotient's polynomials can be read, and its gates have their selectors.** The first two
    fields hold for both ways of computing the quotient, the last for the interpreter
    (`quotientLowering = .vm`, the default) only. That the gate polynomials in the interpreter's
    program have a selector is not here but in the field `compiler` of `Supported`
    (`Gen.Quotient.CompilerOk.selector`): which polynomials the program holds depends on a gas
    heuristic. -/
structure QuotientReadable (I : GenInput) : Prop where
  /-- Every polynomial of the quotient can be read. (True of every key that Rust makes: key
      generation turns every selector into a fixed column, and `query_cells` gives every query its
      index.) -/
  readable : ∀ e ∈ quotientPolys I.vk.cs, e.readable I.vk.cs = true
  /-- The selector of every gate is in a fixed column of the key that holds a simple selector.
      (True of every key that Rust makes: key generation puts every simple selector into such a
      column, and gives the selector the column's number.) -/
  selectors : ∀ g ∈ I.vk.cs.gates.toList, ∀ s ∈ firstSimple g,
    s.index ∈ simpleSelectorColumns I.vk.cs
  /-- For the interpreter: there are at most 256 simple selectors (`maxBuckets`). (Rust's. The
      recorded circuits have at most 22.) -/
  buckets : I.render.quotientLowering = .vm → I.vk.cs.numSimpleSelectors ≤ maxBuckets

instance (I : GenInput) : Decidable (QuotientReadable I) :=
  decidable_of_iff ((∀ e ∈ quotientPolys I.vk.cs, e.readable I.vk.cs = true) ∧
      (∀ g ∈ I.vk.cs.gates.toList, ∀ s ∈ firstSimple g,
        s.index ∈ simpleSelectorColumns I.vk.cs) ∧
      (I.render.quotientLowering = .vm → I.vk.cs.numSimpleSelectors ≤ maxBuckets))
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

end Midfall.Spec
