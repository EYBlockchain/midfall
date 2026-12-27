import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Field.ZMod
import MidfallSecurity.Core.Relation
import Midfall.Spec.Quotient

/-!
# Midfall.Security.Vanishing (Local): row tables, and the gates and trash parts of the relation

## What this file is
The row-level vocabulary of layer B on top of Core's SPEC §5.4 definitions (`Circuit`,
`Assignment`, `Circuit.denote`, `instCol`, `Circuit.Satisfied`, all in `Core/Circuit.lean` and
`Core/Relation.lean`). It used to hold stand-ins for them; those are gone (phase 1, 2026-12-27).
What is left is layer B's own:
- `Tables`, `Tables.eval`: the value of an expression on a row of an abstract table of `n` rows,
  the form the polynomial lemmas of `Gates.lean` are stated in;
- `Circuit.tables`: the tables of a Core circuit and assignment (**defined here, in Core's
  namespace, not by Core**), and `tables_eval_eq_denote`, which says that reading them is Core's
  `Circuit.denote`;
- `GatesHold`, `TrashHolds`: the fields `gates` and `trash` of Core's `Circuit.Satisfied`, as
  separate predicates (`Circuit.Satisfied.gatesHold`, `Circuit.Satisfied.trashHolds`);
- `ZeroOnRows`: a polynomial vanishes on the rows `ω ^ i`.

## What it is for
The row-level meaning of an expression, against which the polynomial lemmas of this layer are
linked.

## Where it sits
Imports `Core/Relation.lean` and the Reference `Spec/Quotient`. Imported by every file of
`Piop/Vanishing/`.

## Main declarations
`rotRow`, `Tables`, `Tables.eval`, `Circuit.tables`, `tables_eval_eq_denote`, `GatesHold`,
`TrashHolds`, `Circuit.Satisfied.gatesHold`, `Circuit.Satisfied.trashHolds`, `ZeroOnRows`.

## How to read it
Rows are `0 .. n-1`; a rotation wraps modulo `n`, as the Rust `get_rotation_idx` (`rem_euclid`),
and as Core's `Circuit.rotRow`. The instance columns are Core's `instCol`: column 0 (committed)
reads zero, column 1 reads the public inputs then zero. The former stand-in `instTable` had the
same definition, so the switch to Core changes no meaning.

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

end Midfall.Security.Vanishing

namespace Midfall.Security

open Vanishing in
/-- The tables of a circuit, an assignment, public inputs and challenge values: the circuit's
    fixed columns, the advice table, Core's instance columns `instCol`, and the challenge values
    (zero out of range). Defined by layer B (not Core) in Core's namespace, so that `Cir.tables`
    reads as before. Used in the hypothesis `Interpolates env (Cir.tables chal inst w) Cir.n`. -/
def Circuit.tables {F : Type} [Zero F] (C : Circuit F) (chal inst : Array F) (w : Assignment F) :
    Tables F :=
  { fixed := C.fixed, advice := w.advice, inst := instCol inst, chal := fun i => chal.getD i 0 }

end Midfall.Security

namespace Midfall.Security.Vanishing

open Midfall.Halo2 Polynomial

/-- **Layer B's rotation is Core's.**
    * In words: `rotRow C.n i r` is the row `C.rotRow i r` of Core.
    * Hypotheses: none.
    * Does not say: anything about other numbers of rows.
    * Proof: both unfold to `Int.toNat ((i + r) % n)`. -/
theorem rotRow_eq_circuit_rotRow {F : Type} (C : Circuit F) (i : ℕ) (r : Rotation) :
    rotRow C.n i r = C.rotRow i r := rfl

/-- **Reading the circuit's tables is Core's `denote`.**
    * In words: the value of an expression on row `i` of `C.tables chal inst w` is Core's
      `C.denote chal inst w i e`.
    * Hypotheses: none.
    * Does not say: anything about polynomials (that is `eval_denotePoly_pow`, `Gates.lean`).
    * Proof: induction on the expression; the leaves agree by definition (same rotation, same
      instance columns `instCol`, same challenge reading). -/
theorem tables_eval_eq_denote {F : Type} [Field F] (C : Circuit F) (chal inst : Array F)
    (w : Assignment F) (i : ℕ) (e : Expression F) :
    (C.tables chal inst w).eval C.n i e = C.denote chal inst w i e := by
  -- Induction on `e`: leaves by `rfl`, inner nodes by the induction hypotheses.
  induction e with
  | constant c => rfl
  | selector s => rfl
  | fixed q => rfl
  | advice q => rfl
  | «instance» q => rfl
  | challenge c => rfl
  | negated a ih => simp only [Tables.eval, Circuit.denote, ih]
  | sum a b iha ihb => simp only [Tables.eval, Circuit.denote, iha, ihb]
  | product a b iha ihb => simp only [Tables.eval, Circuit.denote, iha, ihb]
  | scaled a s ih => simp only [Tables.eval, Circuit.denote, ih]

/-- Field `gates` of SPEC §5.4 `Satisfied`: every gate polynomial is zero on all `n` rows. -/
def GatesHold {F : Type} [Field F] (C : Circuit F) (chal inst : Array F) (w : Assignment F) :
    Prop :=
  ∀ g ∈ C.cs.gates, ∀ P ∈ g.polys, ∀ i < C.n, C.denote chal inst w i P = 0

/-- Field `trash` of SPEC §5.4 `Satisfied`: where a trash selector is `1`, its constraints are 0. -/
def TrashHolds {F : Type} [Field F] (C : Circuit F) (chal inst : Array F) (w : Assignment F) :
    Prop :=
  ∀ T ∈ C.cs.trashcans, ∀ i < C.n, C.denote chal inst w i T.selector = 1 →
    ∀ e ∈ T.constraintExpressions, C.denote chal inst w i e = 0

/-- **`GatesHold` is the field `gates` of Core's relation.**
    * In words: a satisfying assignment satisfies every gate on every row.
    * Hypotheses: `h`, Core's `Satisfied`.
    * Does not say: the converse (the other fields of `Satisfied` are not in `GatesHold`).
    * Proof: the field itself. -/
theorem _root_.Midfall.Security.Circuit.Satisfied.gatesHold {F : Type} [Field F] {C : Circuit F}
    {chal inst : Array F} {w : Assignment F} (h : C.Satisfied chal inst w) :
    GatesHold C chal inst w := h.gates

/-- **`TrashHolds` is the field `trash` of Core's relation.**
    * In words: a satisfying assignment satisfies every trash constraint where its selector is 1.
    * Hypotheses: `h`, Core's `Satisfied`.
    * Does not say: the converse.
    * Proof: the field itself. -/
theorem _root_.Midfall.Security.Circuit.Satisfied.trashHolds {F : Type} [Field F] {C : Circuit F}
    {chal inst : Array F} {w : Assignment F} (h : C.Satisfied chal inst w) :
    TrashHolds C chal inst w := h.trash

/-- A polynomial vanishes on the rows `ω ^ i`, `i < n`. -/
def ZeroOnRows {F : Type} [Field F] (ω : F) (n : ℕ) (f : F[X]) : Prop :=
  ∀ i < n, f.eval (ω ^ i) = 0

end Midfall.Security.Vanishing
