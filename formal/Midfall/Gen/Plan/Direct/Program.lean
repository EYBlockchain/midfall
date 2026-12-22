import Midfall.Gen.Plan.Quotient.Program
import Midfall.Gen.Print

/-!
# Midfall.Gen.Plan.Direct.Program: the gate identities of the direct quotient

## Purpose
The direct quotient has no interpreter: each gate identity is a Yul function whose body follows the
gate's polynomial node by node. Two shapes that the foreign-field gates produce in large numbers are
an exception, and become calls of shared functions: a sum `∑ cᵢ · vᵢ` over neighbouring advice
columns, and a sum `∑ cᵢⱼ · xᵢ · yⱼ` in which the coefficient depends on `i + j` only. This file has
the expressions with these two shapes as leaves, their value, and everything that is read off a list
of them: which vectors, coefficient lists, product tables and constants the contract needs, in which
order, and under which names. Layer 3 (`Gen`) of SPEC §5.3; design: ADR 0009.

In Rust these lists are state that the recognizer fills while it walks the gates. Here an expression
carries its vectors and coefficients itself, and the lists are computed from the expressions
afterwards. So the recognizer is a function of one polynomial, and what it must be proved to
preserve is one number: `DExpr.den`.

## Main definitions
* `Read`: an evaluation or a challenge that a gate reads. `Limbs`: a vector of them.
* `DExpr`: **a gate polynomial, with the two shapes.** `DExpr.den`: its value.
* `GateFn`, `DProgram`: the gates of a key, and the numbers of the other identities.
* `DProgram.vectors`, `tables`, `runs`, `pool`, `smalls`: what the contract stores for them.
* `Read.name`, `DProgram.vecName`, `tableName`, `runName`, `constName`: the names of these.

## Main statements
None (definitions only).

## Proof strategy
Not applicable. The order and the names are tested against Rust's text.

## Assumptions
None.

## Not covered
Where the things are in memory: `Midfall.Gen.Plan.Direct.Place`.

## References
Rust: `src/lowering/quotient_numerator/direct/mod.rs` on the branch `quotient-hybrid`, commit
`d5a7e306`. Line numbers below are of that file. The pin does not have it. PLAN §3, decision 107.
-/
set_option autoImplicit false

namespace Midfall.Gen.Direct
open Midfall.Halo2 Midfall.Gen.Quotient

/-! ### What a gate reads -/

/-- **An evaluation or a challenge that a gate reads** (Rust `DirectSlot`). A fixed column that
    holds a simple selector is not read. -/
inductive Read
  /-- The advice column `c` at the rotation `rot`. -/
  | advice (c : Nat) (rot : Int)
  /-- The fixed column `c` at the rotation `rot`. -/
  | fixed (c : Nat) (rot : Int)
  /-- The instance column `c` at the rotation `rot`. -/
  | inst (c : Nat) (rot : Int)
  /-- The challenge number `i`. -/
  | challenge (i : Nat)
  deriving DecidableEq, Repr

/-- **A vector of limbs** (Rust `LimbVector`): the advice columns `first, …, first + len - 1` at one
    rotation, each plus the constant `shift` if there is one. -/
structure Limbs (F : Type) where
  /-- The rotation. -/
  rot : Int
  /-- The first column. -/
  first : Nat
  /-- The number of columns. -/
  len : Nat
  /-- The constant that is added to every limb. -/
  shift : Option F
  deriving DecidableEq, Repr

/-- The evaluation of limb `i`, without the shift. -/
def Limbs.read {F : Type} (v : Limbs F) (i : Nat) : Read := .advice (v.first + i) v.rot

/-- The same columns without the shift. -/
def Limbs.base {F : Type} (v : Limbs F) : Limbs F := { v with shift := none }

/-- **The value of limb `i`**, when the evaluations and challenges have the values `ρ`. -/
def Limbs.den {F : Type} [CommRing F] (ρ : Read → F) (v : Limbs F) (i : Nat) : F :=
  ρ (v.read i) + v.shift.getD 0

/-! ### Expressions -/

/-- **A gate polynomial, with two shapes as leaves** (Rust `DirectExpr`). -/
inductive DExpr (F : Type)
  /-- A constant. -/
  | const (c : F)
  /-- A simple selector, whose value is 1: the identity goes to the selector's bucket instead. -/
  | one
  /-- An evaluation or a challenge. -/
  | read (s : Read)
  /-- `-a`. -/
  | neg (a : DExpr F)
  /-- `a + b`. -/
  | add (a b : DExpr F)
  /-- `a · b`. -/
  | mul (a b : DExpr F)
  /-- `∑ cs[i] · v[i]`: a call of `sum_exprs`. -/
  | sum (cs : List F) (v : Limbs F)
  /-- `∑ cs[i + j] · x[i] · y[j]`: a call of `sum_exprs_by_degree`, on the table of the sums of
      products `x[i] · y[j]` with the same `i + j`. -/
  | pairs (cs : List F) (x y : Limbs F)
  deriving DecidableEq, Repr

/-- **Word `t` of the table of products** of two vectors: the sum of `x[i] · y[j]` over all `i` and
    `j` with `i + j = t`. -/
def tableDen {F : Type} [CommRing F] (ρ : Read → F) (x y : Limbs F) (t : Nat) : F :=
  (((List.range x.len).filter fun i => i ≤ t ∧ t - i < y.len).map fun i =>
    x.den ρ i * y.den ρ (t - i)).sum

/-- **The value of an expression**, when the evaluations and challenges have the values `ρ`. -/
def DExpr.den {F : Type} [CommRing F] (ρ : Read → F) : DExpr F → F
  | .const c => c
  | .one => 1
  | .read s => ρ s
  | .neg a => -a.den ρ
  | .add a b => a.den ρ + b.den ρ
  | .mul a b => a.den ρ * b.den ρ
  | .sum cs v => (cs.zipIdx.map fun c => c.1 * v.den ρ c.2).sum
  | .pairs cs x y => (cs.zipIdx.map fun c => c.1 * tableDen ρ x y c.2).sum

/-! ### What an expression uses

All lists are in the order of evaluation, the left operand first, with repetitions. -/

/-- The kind of a coefficient list (Rust `RunKind`): of a sum over a vector, or of a sum of
    products, grouped by `i + j`. -/
inductive RunKind
  /-- For `DExpr.sum`. -/
  | linear
  /-- For `DExpr.pairs`. -/
  | byDegree
  deriving DecidableEq, Repr

section Uses
variable {F : Type}

/-- The coefficient lists. -/
def DExpr.runs : DExpr F → List (RunKind × List F)
  | .neg a => a.runs
  | .add a b | .mul a b => a.runs ++ b.runs
  | .sum cs _ => [(.linear, cs)]
  | .pairs cs _ _ => [(.byDegree, cs)]
  | _ => []

/-- The vectors of the sums, with their shifts. -/
def DExpr.sumVecs : DExpr F → List (Limbs F)
  | .neg a => a.sumVecs
  | .add a b | .mul a b => a.sumVecs ++ b.sumVecs
  | .sum _ v => [v]
  | _ => []

/-- The pairs of vectors whose table of products is read. -/
def DExpr.tables : DExpr F → List (Limbs F × Limbs F)
  | .neg a => a.tables
  | .add a b | .mul a b => a.tables ++ b.tables
  | .pairs _ x y => [(x, y)]
  | _ => []

/-- The constants outside the two shapes. -/
def DExpr.consts : DExpr F → List F
  | .const c => [c]
  | .neg a => a.consts
  | .add a b | .mul a b => a.consts ++ b.consts
  | _ => []

/-- The same with the shifts of the vectors, each where its vector is read. -/
def DExpr.constsShifts : DExpr F → List F
  | .const c => [c]
  | .neg a => a.constsShifts
  | .add a b | .mul a b => a.constsShifts ++ b.constsShifts
  | .sum _ v => v.shift.toList
  | _ => []

/-- The evaluations and challenges outside the two shapes. -/
def DExpr.reads : DExpr F → List Read
  | .read s => [s]
  | .neg a => a.reads
  | .add a b | .mul a b => a.reads ++ b.reads
  | _ => []

end Uses

/-! ### The program -/

/-- **A gate identity** (Rust `DirectGateIdentity`). -/
structure GateFn (F : Type) where
  /-- The gate's number in the constraint system. -/
  gate : Nat
  /-- The gate's name. For a comment. -/
  gateName : String
  /-- The number of the polynomial in the gate. -/
  poly : Nat
  /-- The constraint's name. For a comment. -/
  constraint : String
  /-- The accumulator or bucket. -/
  target : Target
  /-- The polynomial. -/
  expr : DExpr F

/-- **What the direct quotient's gates are printed from** (Rust `DirectQuotientProgram`). -/
structure DProgram (F : Type) where
  /-- The gate identities, in the order of the powers of `y`. -/
  gates : List (GateFn F)
  /-- The numbers of identities of the permutation argument, of the lookups and of the trash
      arguments. They follow the gates in this order. -/
  counts : Counts
  /-- The fixed columns that hold a simple selector: bucket `s` belongs to entry `s`. -/
  cols : List Nat
  /-- The vectors that the gates suggest, without shift, used or not, by rotation and column. -/
  bases : List (Limbs F)

namespace DProgram

/-- The number of all identities, `m`. Identity `j` has the weight `y^(m - 1 - j)`. -/
def m {F : Type} (P : DProgram F) : Nat := P.gates.length + P.counts.total

section
variable {F : Type} [DecidableEq F] (P : DProgram F)

/-- **The coefficient lists**, each once, by first use (Rust `intern_run`). -/
def runs : List (RunKind × List F) := (P.gates.flatMap (·.expr.runs)).eraseDups

/-- **The tables of products**: one for each gate and pair of vectors, by first use (Rust
    `intern_table`). -/
def tables : List (Nat × Limbs F × Limbs F) :=
  (P.gates.flatMap fun g => g.expr.tables.map (g.gate, ·)).eraseDups

/-- The vectors with a shift, each once, by first use (Rust `intern_shifted`). -/
def shifted : List (Limbs F) :=
  ((P.gates.flatMap (·.expr.sumVecs)).filter (·.shift.isSome)).eraseDups

/-- The vectors that some expression reads, all without their shifts: a shifted vector is computed
    from the one without shift. -/
def usedBases : List (Limbs F) :=
  P.gates.flatMap fun g =>
    (g.expr.sumVecs ++ g.expr.tables.flatMap fun t => [t.1, t.2]).map (·.base)

/-- **All vectors that the contract names** (Rust `prune_vectors`): those without shift that are
    used, in the order of `bases`; then those with a shift. -/
def vectors : List (Limbs F) := P.bases.filter (P.usedBases.contains ·) ++ P.shifted

end

/-! ### Constants

A constant of at least four bytes is a word of the key's table, `QC_i`; a smaller one is a Solidity
constant, `QK_0x…`, which the compiler puts into the code (Rust `is_pooled`, `POOL_MIN_BYTES`). -/

section
variable {p : ℕ} (P : DProgram (Fr p))

/-- The constant is a word of the key's table. -/
def pooled (c : Fr p) : Bool := 2 ^ 24 ≤ c.val

/-- **The constants in the key's table**, each once, by first use (Rust `collect_pool`). -/
def pool : List (Fr p) := ((P.gates.flatMap (·.expr.constsShifts)).filter pooled).eraseDups

/-- **The small constants**, each once: those of the expressions by first use, then the shifts
    (Rust `small_constants`, `emit.rs`). -/
def smalls : List (Fr p) :=
  ((P.gates.flatMap (·.expr.consts) ++ P.vectors.filterMap (·.shift)).filter
    (!pooled ·)).eraseDups

/-- **The constant table**, words in the key's payload: the coefficient lists with their zeros, then
    the constants (Rust `table_words`). -/
def tableWords : List (Fr p) := P.runs.flatMap (·.2) ++ P.pool

end

end DProgram

/-! ### Names -/

/-- The end of a name for a rotation (Rust `rotation_suffix`). -/
def rotSuffix : Int → String
  | 0 => ""
  | 1 => "_NEXT"
  | -1 => "_PREV"
  | .ofNat r => s!"_NEXT{r}"
  | .negSucc r => s!"_PREV{r + 1}"

/-- The name of the constant that holds the address of an evaluation (Rust `DirectSlot::name`). -/
def Read.name : Read → String
  | .advice c rot => s!"EV_A{c}{rotSuffix rot}"
  | .fixed c rot => s!"EV_F{c}{rotSuffix rot}"
  | .inst c rot => s!"EV_I{c}{rotSuffix rot}"
  | .challenge i => s!"EV_CHALLENGE_{i}"

/-- The columns and the rotation of a vector, as in its name. -/
def colsName {F : Type} (v : Limbs F) : String :=
  s!"A{v.first}_A{v.first + v.len - 1}{rotSuffix v.rot}"

/-- **The name of a table of products**: the gate's number and the two vectors. -/
def tableName {F : Type} (t : Nat × Limbs F × Limbs F) : String :=
  s!"T_G{t.1}_{colsName t.2.1}_X_{colsName t.2.2}"

namespace DProgram
section
variable {F : Type} [DecidableEq F] (P : DProgram F)

/-- **The name of a vector** (Rust `name_objects`). Several shifts of the same columns are
    numbered. -/
def vecName (v : Limbs F) : String :=
  match v.shift with
  | none => s!"LIMBS_{colsName v}"
  | some _ =>
      let same := P.shifted.filter (·.base = v.base)
      if same.length ≤ 1 then s!"SHIFTED_LIMBS_{colsName v}"
      else s!"SHIFTED_LIMBS_{colsName v}_{same.idxOf v}"

/-- **The name of a coefficient list**: its number among those of its kind. -/
def runName (c : RunKind × List F) : String :=
  let i := (P.runs.filter (·.1 = c.1)).idxOf c
  match c.1 with
  | .linear => s!"COEFF_RUN_{i}"
  | .byDegree => s!"COEFF_RUN_BY_DEGREE_{i}"

end

/-- The name of a constant: `QC_i` for number `i` of the table, `QK_0x…` for a small one. -/
def constName {p : ℕ} (P : DProgram (Fr p)) (c : Fr p) : String :=
  if pooled c then s!"QC_{P.pool.idxOf c}" else "QK_" ++ Midfall.Ir.NumFmt.show c.val .hexMin

end DProgram

end Midfall.Gen.Direct
