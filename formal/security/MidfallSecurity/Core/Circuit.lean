import Midfall.Reference.Exec.Circuit
import Mathlib.LinearAlgebra.Lagrange

/-!
# Core.Circuit: circuits, assignments, rows, the value of an expression on a row (CRUDE)

## What this file is
SECURITY-SPEC §5.4, first half: `Circuit`, `Assignment`, the number of rows `n`, the usable rows,
the rotation of a row, the reading of the two instance columns, `denote` (the value of a Reference
`Expression` on one row of the table), the cells of the permutation argument, and the polynomials
the key commits to (`fixedPoly`, `sigmaPoly`).

## What it is for
The relation (`Core/Relation.lean`) and the key predicate (`Core/Key.lean`) are stated with these.

## Where it sits
Imports `Midfall.Reference.Exec.Circuit` (the real `Expression`, `ConstraintSystem`) and Mathlib's
Lagrange interpolation. Imported by `Core/Relation.lean`, `Core/Key.lean`.

## The main declarations
`Circuit`, `Assignment`, `Circuit.n`, `Circuit.blinding`, `Circuit.usable`, `Circuit.rotRow`,
`instCol`, `Circuit.denote`, `Circuit.cell`, `Circuit.permCells`, `Circuit.fixedPoly`,
`Circuit.sigmaPoly`.

## How to read it
Rows are natural numbers taken modulo `n = 2 ^ k`. A query reads the column named in the query
node (`columnIndex`, `rotation`), not the query's position: `KeyOf.queries` (`Core/Key.lean`)
says the two agree, as the verifier reads by position (research 01, D12).

## What it does not do
No polynomial identity of the protocol; no claim that the definitions match the Rust prover.
CRUDE SKELETON (2026-12-24): one-line docstrings; checked only by compilation.
-/

set_option autoImplicit false

open Polynomial Midfall.Halo2

namespace Midfall.Security

/-- A circuit: the constraint system of the key and the data the key only commits to. -/
structure Circuit (F : Type) where
  /-- Gates, queries, lookups, trash arguments, column counts. -/
  cs : ConstraintSystem F
  /-- The table has `n = 2 ^ k` rows. -/
  k : ℕ
  /-- A primitive `n`-th root of unity (`KeyOf.domain` says so). -/
  ω : F
  /-- Separates the columns of the permutation argument (`PermutationOk` says how). -/
  δ : F
  /-- Fixed column, row ↦ value; selectors included. -/
  fixed : ℕ → ℕ → F
  /-- (permutation column, row) ↦ the cell it must equal. -/
  σ : ℕ × ℕ → ℕ × ℕ

/-- The witness: the advice table only (column, row ↦ value). -/
structure Assignment (F : Type) where
  /-- Advice column, row ↦ value. -/
  advice : ℕ → ℕ → F

namespace Circuit

variable {F : Type}

/-- The number of rows, `2 ^ k`. -/
def n (C : Circuit F) : ℕ := 2 ^ C.k

/-- The number of blinding rows `b`, `cs.blindingFactors`; `0` if it faults
    (`KeyShape.blinding` excludes that). -/
def blinding (C : Circuit F) : ℕ :=
  match C.cs.blindingFactors with
  | .ok b => b
  | .error _ => 0

/-- The number of usable rows, `n - (b + 1)`, exactly as Rust (`keygen.rs:262`): the row
    `n - (b + 1)` (where `l_last = 1`) is not usable. -/
def usable (C : Circuit F) : ℕ := C.n - (C.blinding + 1)

/-- Row `i` rotated by `r`, modulo `n` (`rem_euclid`, `evaluation.rs:12-13`). -/
def rotRow (C : Circuit F) (i : ℕ) (r : Rotation) : ℕ :=
  Int.toNat (((i : ℤ) + r.int) % (C.n : ℤ))

end Circuit

/-- The instance columns as `Reference.verify` fixes them: column 0 is the committed instance column
    (commitment the identity, so the zero column), column 1 the public inputs `inst` on its first
    rows and zero after; any other column reads zero (`KeyShape` forbids it). -/
def instCol {F : Type} [Zero F] (inst : Array F) (col row : ℕ) : F :=
  if col = 1 then inst.getD row 0 else 0

namespace Circuit

variable {F : Type} [Field F]

/-- The value of an expression on row `i`: queries read the table at the rotated row, a challenge
    node reads `chal` (zero out of range), instance queries read `instCol inst`. A virtual selector
    reads `0`: `KeyOf.queries` excludes it (the verifier panics on it, `plonk/mod.rs:532`). -/
def denote (C : Circuit F) (chal inst : Array F) (w : Assignment F) (i : ℕ) :
    Expression F → F
  | .constant c => c
  | .selector _ => 0
  | .fixed q => C.fixed q.columnIndex (C.rotRow i q.rotation)
  | .advice q => w.advice q.columnIndex (C.rotRow i q.rotation)
  | .instance q => instCol inst q.columnIndex (C.rotRow i q.rotation)
  | .challenge c => chal.getD c.index 0
  | .negated a => - C.denote chal inst w i a
  | .sum a b => C.denote chal inst w i a + C.denote chal inst w i b
  | .product a b => C.denote chal inst w i a * C.denote chal inst w i b
  | .scaled a s => C.denote chal inst w i a * s

/-- The value of cell `(j, r)`: row `r` of the `j`-th column of `cs.permutation.columns`, whatever
    its kind. -/
def cell (C : Circuit F) (inst : Array F) (w : Assignment F) (c : ℕ × ℕ) : F :=
  match C.cs.permutation.columns[c.1]? with
  | some col =>
      match col.columnType with
      | .advice _ => w.advice col.index c.2
      | .fixed => C.fixed col.index c.2
      | .instance => instCol inst col.index c.2
  | none => 0

/-- The cells of the permutation argument: a permutation column and a usable row
    (research 02 §2.1: the row `u` and the blinding rows are not cells). -/
def permCells (C : Circuit F) : Set (ℕ × ℕ) :=
  {c | c.1 < C.cs.permutation.columns.size ∧ c.2 < C.usable}

/-- The polynomial of fixed column `c`: the interpolation of its `n` values on `ω ^ i`. -/
noncomputable def fixedPoly (C : Circuit F) (c : ℕ) : F[X] :=
  Lagrange.interpolate (Finset.range C.n) (fun i => C.ω ^ i) (fun i => C.fixed c i)

/-- The label of a cell, `δ ^ j * ω ^ r` (`permutation/keygen.rs:201-241`). -/
def label (C : Circuit F) (c : ℕ × ℕ) : F := C.δ ^ c.1 * C.ω ^ c.2

/-- The sigma polynomial of permutation column `j`: the interpolation of the labels
    `label (σ (j, r))` on `ω ^ r`, for all `n` rows. -/
noncomputable def sigmaPoly (C : Circuit F) (j : ℕ) : F[X] :=
  Lagrange.interpolate (Finset.range C.n) (fun r => C.ω ^ r) (fun r => C.label (C.σ (j, r)))

end Circuit

end Midfall.Security
