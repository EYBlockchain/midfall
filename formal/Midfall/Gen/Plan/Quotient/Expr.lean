import Midfall.Reference.Exec.Circuit

/-!
# Midfall.Gen.Plan.Quotient.Expr: the quotient compiler's expressions, and the lowering of gates

## Purpose
The first pass of the quotient compiler (SPEC §7.4; `docs/quotient-compiler-inventory.md` §2 and
§10.2, file 1). A gate of the circuit is an `Expression` over column queries. The compiler works on
a smaller type, `QExpr`: constants, words of the verifier's memory, addition, multiplication,
negation. `lower` replaces every query by the memory word that holds its evaluation, and a query of
a simple selector by the constant 1, because the linearization takes the selector out of the gate
and the Reference verifier puts 1 in its place (`Verifier.readFixedEvals`). Layer 3 (`Gen`) of
SPEC §5.3: it runs in the generator and contains no proof; its correctness is
`Midfall.Proofs.Quotient.lower_correct`.

## Main definitions
* `QMem`, `QExpr`: memory operands and the compiler's expressions.
* `QExpr.den`: the value of an expression, given the values of the memory words.
* `QError`: why the compiler refuses a gate.
* `QLayout`: where the evaluations and challenges are in memory.
* `isQuery`: a query's index names the key's query for its column and rotation.
* `lower`: the lowering.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None. Where the Rust code would panic, `lower` returns an error.

## References
`src/lowering/quotient_numerator/vm/mod.rs` of `proofs/solidity-verifier` at the pin `33281c58`:
949-960 (`QuotientExpr`), 1034-1041 (`QuotientMem`), 2338-2359 (`quotient_expr_from_expression`),
2362-2420 (`DataQuotientExpressionEnv`). SPEC §7.4; PLAN §3 decision 55.
-/
set_option autoImplicit false

namespace Midfall.Gen.Quotient
open Midfall.Halo2

/-- **A memory operand** (Rust `QuotientMem`, `vm/mod.rs:1034`). Rust's third form, a token with an
    offset, does not occur in gates and is left out. -/
inductive QMem
  /-- A word at a known byte address (Rust `Literal`). -/
  | lit (p : Nat)
  /-- A word named by a symbol of the generated contract (Rust `Token`), by its number in
      `QUOTIENT_MEM_TOKEN_TABLE`. A gate produces only number 9, `INSTANCE_EVAL_MPTR`. -/
  | token (t : Nat)
  deriving DecidableEq, Repr

/-- **An expression of the quotient compiler** (Rust `QuotientExpr`, `vm/mod.rs:949-960`), over the
    scalar field `F`.

    Difference from Rust: a constant is a scalar, not a word. Rust's words are canonical by
    convention (`fe_to_u256`); here a constant cannot be anything else, and it is written as a
    word when it enters the constant table. -/
inductive QExpr (F : Type)
  /-- A constant. -/
  | const (c : F)
  /-- A word of the verifier's memory. -/
  | mem (m : QMem)
  /-- A sum. -/
  | add (a b : QExpr F)
  /-- A product. -/
  | mul (a b : QExpr F)
  /-- A negation. -/
  | neg (a : QExpr F)
  deriving DecidableEq, Repr

/-- **The value of an expression**, when the memory operand `m` has the value `v m`. Used by the
    statements about the passes, never by the generator. -/
def QExpr.den {F : Type} [CommRing F] (v : QMem → F) : QExpr F → F
  | .const c => c
  | .mem m => v m
  | .add a b => a.den v + b.den v
  | .mul a b => a.den v * b.den v
  | .neg a => -a.den v

/-- **Why the compiler refuses a gate.** Every `panic`, `expect` and `assert` of the Rust code on
    this path is one of these, and so is every form whose instruction is not proved. -/
inductive QError
  /-- The gate contains a virtual selector; the key generation must have replaced it by a fixed
      column (Rust panics, `vm/mod.rs:2374-2376`). -/
  | virtualSelector
  /-- A query's index is missing, or is not the key's query for the column and rotation. Rust does
      not check this: it looks the evaluation up by column and rotation, while the Reference
      verifier uses the index. -/
  | queryIndex (col : Nat) (rot : Int)
  /-- The layout has no evaluation for the query (Rust `expect("… eval present")`). -/
  | missingEval (col : Nat) (rot : Int)
  /-- The layout has no word for the challenge (Rust indexes a vector, `vm/mod.rs:2419`). -/
  | missingChallenge (i : Nat)
  /-- The constant table is full (Rust `assert`, `vm/mod.rs:1791`). -/
  | tooManyConstants
  /-- The gate needs the instruction with this opcode, which the proved interpreter does not
      have. -/
  | opcode (op : Nat)
  deriving DecidableEq, Repr

/-- **Where the evaluations and the challenges are in memory**: the part of Rust's `Data`
    (`src/lowering/encoding/mod.rs:226-293`) that gates use. Addresses are byte addresses. -/
structure QLayout where
  /-- `fixed_evals`: the evaluation of a fixed column at a rotation; none for a simple selector. -/
  fixed : Nat → Int → Option Nat
  /-- `advice_evals`. -/
  advice : Nat → Int → Option Nat
  /-- `committed_instance_evals`. -/
  committed : Nat → Int → Option Nat
  /-- `challenges`, by the challenge's index. -/
  challenge : Nat → Option Nat
  /-- The address a memory token stands for (number 9: `INSTANCE_EVAL_MPTR`, where the contract
      puts the evaluation of the public inputs it computes itself). -/
  token : Nat → Nat
  /-- `num_committed_instances`: instance columns below this number are committed. -/
  numCommitted : Nat

/-- The token of `INSTANCE_EVAL_MPTR` (`Q_MEM_INSTANCE_EVAL`, `vm/mod.rs:612`). -/
def instanceEvalToken : Nat := 9

/-- **The query's index names the key's query for this column and rotation.** `qs` is the key's list
    of queries of one kind. The Reference verifier reads evaluation number `idx`; the generator
    looks up column and rotation; the two agree because of this test. -/
def isQuery (qs : Array (Column × Rotation)) (idx : Option Nat) (col : Nat) (rot : Rotation) :
    Bool :=
  match idx with
  | none => false
  | some i => match qs[i]? with
    | some q => q.1.index == col && q.2.int == rot.int
    | none => false

/-- The memory word at an address the layout gives, or the error `e` when it gives none (Rust
    `word_to_quotient_expr` after `expect`, `vm/mod.rs:2423-2430`). -/
def memAt {F : Type} (e : QError) : Option Nat → Except QError (QExpr F)
  | some p => .ok (.mem (.lit p))
  | none => .error e

/-- **The lowering of a gate expression** (Rust `quotient_expr_from_expression` with the closures
    of `DataQuotientExpressionEnv`, `vm/mod.rs:2338-2420`). `cs` is the key's constraint
    system.

    * A fixed query of a simple selector's column is the constant 1; every other query is the word
      that holds its evaluation; a query of a public (not committed) instance column is token 9.
    * `scaled a c` is the product of `a` and the constant `c`, in this order.
    * Nothing is simplified: Rust does not either.

    Difference from Rust: the test `isQuery`, see `QError.queryIndex`. -/
def lower {F : Type} [One F] (cs : ConstraintSystem F) (L : QLayout) :
    Expression F → Except QError (QExpr F)
  | .constant c => .ok (.const c)
  | .selector _ => .error .virtualSelector
  | .fixed q =>
      if isQuery cs.fixedQueries q.index q.columnIndex q.rotation then
        if cs.hasSimpleSelectorCol q.columnIndex then .ok (.const 1)
        else memAt (.missingEval q.columnIndex q.rotation.int)
          (L.fixed q.columnIndex q.rotation.int)
      else .error (.queryIndex q.columnIndex q.rotation.int)
  | .advice q =>
      if isQuery cs.adviceQueries q.index q.columnIndex q.rotation then
        memAt (.missingEval q.columnIndex q.rotation.int) (L.advice q.columnIndex q.rotation.int)
      else .error (.queryIndex q.columnIndex q.rotation.int)
  | .instance q =>
      if isQuery cs.instanceQueries q.index q.columnIndex q.rotation then
        if q.columnIndex < L.numCommitted then
          memAt (.missingEval q.columnIndex q.rotation.int)
            (L.committed q.columnIndex q.rotation.int)
        else .ok (.mem (.token instanceEvalToken))
      else .error (.queryIndex q.columnIndex q.rotation.int)
  | .challenge c => memAt (.missingChallenge c.index) (L.challenge c.index)
  | .negated a => do
      let x ← lower cs L a
      .ok (.neg x)
  | .sum a b => do
      let x ← lower cs L a
      let y ← lower cs L b
      .ok (.add x y)
  | .product a b => do
      let x ← lower cs L a
      let y ← lower cs L b
      .ok (.mul x y)
  | .scaled a c => do
      let x ← lower cs L a
      .ok (.mul x (.const c))

end Midfall.Gen.Quotient
