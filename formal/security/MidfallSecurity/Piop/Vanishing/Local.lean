import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Field.ZMod
import Midfall.Reference.Exec.Circuit
import Midfall.Spec.Quotient

/-!
# Midfall.Security.Vanishing (Local): STAND-INS for Core definitions

## What this file is
Temporary stand-ins for the SPEC §5.4 definitions (`Circuit`, `Assignment`, row-level `denote`)
that `MidfallSecurity/Core/` does not provide yet. To be replaced by `Core/Circuit.lean` and
`Core/Relation.lean` when they compile; the statements of this layer then do not change.

## What it is for
The row-level meaning of an expression, against which the polynomial lemmas of this layer are linked.

## Where it sits
Imports the Reference `Exec/Circuit` and `Spec/Quotient`. Imported by every file of `Piop/Vanishing/`.

## Main declarations
`Tables`, `rotRow`, `Tables.eval`, `Circuit`, `Assignment`, `Circuit.denote`, `ZeroOnRows`.

## How to read it
Rows are `0 .. n-1`; a rotation wraps modulo `n`, as the Rust `get_rotation_idx` (`rem_euclid`).

## What it does not do
No relation between `Circuit` and a key (`KeyOf` is Core's); no lookups or copies.
-/

set_option autoImplicit false

namespace Midfall.Security.Vanishing

open Midfall.Halo2 Polynomial

/-- The row of a query at rotation `rot` from row `i`, wrapping modulo `n`. -/
def rotRow (n i : ℕ) (rot : Rotation) : ℕ := (((i : ℤ) + rot.int) % (n : ℤ)).toNat

/-- The three tables of values and the challenge values: what an expression reads on a row. -/
structure Tables (F : Type) where
  fixed : ℕ → ℕ → F
  advice : ℕ → ℕ → F
  inst : ℕ → ℕ → F
  chal : ℕ → F

/-- The value of an expression on row `i` of `n` (a virtual selector reads `0`). -/
def Tables.eval {F : Type} [Field F] (T : Tables F) (n i : ℕ) : Expression F → F
  | .constant c => c
  | .selector _ => 0
  | .fixed q => T.fixed q.columnIndex (rotRow n i q.rotation)
  | .advice q => T.advice q.columnIndex (rotRow n i q.rotation)
  | .instance q => T.inst q.columnIndex (rotRow n i q.rotation)
  | .challenge c => T.chal c.index
  | .negated a => - T.eval n i a
  | .sum a b => T.eval n i a + T.eval n i b
  | .product a b => T.eval n i a * T.eval n i b
  | .scaled a s => T.eval n i a * s

/-- STAND-IN for SPEC §5.4 `Circuit`. -/
structure Circuit (F : Type) where
  cs : ConstraintSystem F
  k : ℕ
  ω : F
  δ : F
  fixed : ℕ → ℕ → F
  σ : ℕ × ℕ → ℕ × ℕ

/-- STAND-IN for SPEC §5.4 `Assignment`: the advice table. -/
structure Assignment (F : Type) where
  advice : ℕ → ℕ → F

/-- The number of rows, `2 ^ k`. -/
def Circuit.n {F : Type} (C : Circuit F) : ℕ := 2 ^ C.k

/-- The instance table: column 0 (committed) reads zero, column 1 reads `inst` then zero. -/
def instTable {F : Type} [Zero F] (inst : Array F) (c r : ℕ) : F :=
  if c = 1 then inst.getD r 0 else 0

/-- The tables of a circuit, an assignment, public inputs and challenge values. -/
def Circuit.tables {F : Type} [Zero F] (C : Circuit F) (chal inst : Array F) (w : Assignment F) :
    Tables F :=
  { fixed := C.fixed, advice := w.advice, inst := instTable inst, chal := fun i => chal.getD i 0 }

/-- STAND-IN for SPEC §5.4 `Circuit.denote`: the value of an expression on row `i`. -/
def Circuit.denote {F : Type} [Field F] (C : Circuit F) (chal inst : Array F) (w : Assignment F)
    (i : ℕ) (e : Expression F) : F :=
  (C.tables chal inst w).eval C.n i e

/-- Field `gates` of SPEC §5.4 `Satisfied`: every gate polynomial is zero on all `n` rows. -/
def GatesHold {F : Type} [Field F] (C : Circuit F) (chal inst : Array F) (w : Assignment F) :
    Prop :=
  ∀ g ∈ C.cs.gates, ∀ P ∈ g.polys, ∀ i < C.n, C.denote chal inst w i P = 0

/-- Field `trash` of SPEC §5.4 `Satisfied`: where a trash selector is `1`, its constraints are 0. -/
def TrashHolds {F : Type} [Field F] (C : Circuit F) (chal inst : Array F) (w : Assignment F) :
    Prop :=
  ∀ T ∈ C.cs.trashcans, ∀ i < C.n, C.denote chal inst w i T.selector = 1 →
    ∀ e ∈ T.constraintExpressions, C.denote chal inst w i e = 0

/-- A polynomial vanishes on the rows `ω ^ i`, `i < n`. -/
def ZeroOnRows {F : Type} [Field F] (ω : F) (n : ℕ) (f : F[X]) : Prop :=
  ∀ i < n, f.eval (ω ^ i) = 0

end Midfall.Security.Vanishing
