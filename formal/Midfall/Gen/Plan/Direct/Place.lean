import Midfall.Gen.Plan.Direct.Program
import Midfall.Gen.Plan.Quotient.Parts

/-!
# Midfall.Gen.Plan.Direct.Place: the addresses of the direct quotient

## Purpose
The second pass of the direct quotient's compiler. The first one (`Direct.Recognize`) gives a
program (`DProgram`) that speaks of evaluations, vectors, tables and constants. This one says where
each of them is in memory. Layer 3 (`Gen`) of SPEC §5.3; design: ADR 0009.

## Main definitions
* `readAddr`: the address of an evaluation, from the same function (`evalWord`) that the pass before
  it uses.
* `Placed`: a program with the addresses of its evaluations and of the memory's regions.
* `Placed.adjacent`: a vector whose limbs are neighbours in the evaluation table is read there.
* `Area`, `Placed.areas`, `offsetOf`: what needs scratch memory, and where each area starts.
* `Placed.limbAt`, `Placed.tableAt`: the memory word of a limb and of an entry of a table.
* `Placed.runAddr`, `Placed.poolAddr`: the addresses in the key's table.

## The memory
The quotient's region starts at `Q_MAIN_ACC`. In words:

    0          the sum of the identities without a selector (Q_MAIN_ACC)
    1          r (Q_R_MPTR)
    2          y^0, …, y^(m-1) (Y_POW_MPTR, YP_k)
    2 + m      the copied vectors, the shifted vectors, the tables of products
    then       the scratch of the permutation argument and of the lookups

The selectors' sums (`Q_BUCKET_s`) are the words before it. In the annotated code, word 0 is
`numer[0]`, the powers are `spow[k]`, the rest is the region `msm`, which starts at word 0 too.

## Main statements
None (definitions only).

## Proof strategy
The areas are a list, and an area starts where those before it end (`offsetOf`). So two areas do not
overlap, whatever the list is, and one lemma on lists says so.

## Assumptions
None.

## Not covered
Nothing here says that the regions fit: `MainMap.ok` tests it for the whole main block.

## References
Rust: `src/lowering/quotient_numerator/direct/layout.rs` (`DirectLayout::bind`) on the branch
`quotient-hybrid`, commit `d5a7e306`. PLAN §3, decision 107;
`docs/adr/0009-the-direct-quotient-is-a-proved-option.md`.
-/
set_option autoImplicit false

namespace Midfall.Gen.Direct
open Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2 Midfall.Gen.Quotient

/-- **The address of an evaluation or a challenge** (Rust `direct_slot_resolver`); none if the proof
    has no such evaluation. -/
def readAddr {p : ℕ} (cs : ConstraintSystem (Fr p)) (L : QLayout) (s : Read) : Option Nat :=
  let word k c rot := ((evalWord cs L k c rot).toOption.join).map EvalWord.addr
  match s with
  | .advice c rot => word .advice c rot
  | .fixed c rot => word .fixed c rot
  | .inst c rot => word .instance c rot
  | .challenge i => word .challenge i 0

/-- **Where `x` starts** if the elements of `l` lie one after the other and `size` is their
    length. -/
def offsetOf {α : Type} [DecidableEq α] (size : α → Nat) (l : List α) (x : α) : Nat :=
  ((l.takeWhile (· ≠ x)).map size).sum

/-- **What needs scratch memory.** -/
inductive Area (F : Type)
  /-- The limbs of a vector. -/
  | vec (v : Limbs F)
  /-- A table of products. -/
  | tab (t : Nat × Limbs F × Limbs F)
  deriving DecidableEq

/-- The words of an area. -/
def Area.size {F : Type} : Area F → Nat
  | .vec v => v.len
  | .tab t => t.2.1.len + t.2.2.len - 1

/-- **A program with its addresses** (Rust `DirectLayout`). -/
structure Placed (p : ℕ) where
  /-- The program. -/
  P : DProgram (Fr p)
  /-- The regions of the main block and the words that have a name. Its interpreter stack is the
      scratch of the permutation argument and the lookups. -/
  A : QuotientMap
  /-- The address of each evaluation that the program reads. -/
  addr : Read → Nat

namespace Placed
variable {p : ℕ} (D : Placed p)

/-- The number of the word of an evaluation in the region `data`. -/
def dataAt (s : Read) : Nat := dataIx D.A.dataBase (D.addr s)

/-! ### The vectors -/

/-- **The vector is read where the evaluations are**: it has no shift, and its limbs have
    neighbouring addresses. -/
def adjacent (v : Limbs (Fr p)) : Bool :=
  v.shift.isNone && (List.range v.len).all fun i => D.addr (v.read i) == D.addr (v.read 0) + 32 * i

/-- **The vectors that are copied**, so that their limbs become neighbours (Rust `view_copies`). -/
def copied : List (Limbs (Fr p)) := D.P.vectors.filter fun v => v.shift.isNone && !D.adjacent v

/-- **The areas**, in the order of their addresses. -/
def areas : List (Area (Fr p)) :=
  D.copied.map .vec ++ D.P.shifted.map .vec ++ D.P.tables.map .tab

/-- The words of all areas (Rust `gate_scratch_words`). -/
def areaWords : Nat := (D.areas.map Area.size).sum

/-- **The first word of an area**, in the region `msm`. -/
def areaAt (a : Area (Fr p)) : Nat := 2 + D.P.m + offsetOf Area.size D.areas a

/-- The address of a word of the region `msm`. -/
def msmAddr (i : Nat) : Nat := D.A.numer + 32 * i

/-- **The memory word of limb `i`**: its region and its number there. -/
def limbAt (v : Limbs (Fr p)) (i : Nat) : RegionName × Nat :=
  if D.adjacent v then ("data", D.dataAt (v.read i)) else ("msm", D.areaAt (.vec v) + i)

/-- The address of a vector, the value of the constant with its name. -/
def vecAddr (v : Limbs (Fr p)) : Nat :=
  if D.adjacent v then D.addr (v.read 0) else D.msmAddr (D.areaAt (.vec v))

/-! ### The tables -/

/-- The word of entry `k` of a table of products, in the region `msm`. -/
def tableAt (t : Nat × Limbs (Fr p) × Limbs (Fr p)) (k : Nat) : Nat := D.areaAt (.tab t) + k

/-- The address of a table of products. -/
def tableAddr (t : Nat × Limbs (Fr p) × Limbs (Fr p)) : Nat := D.msmAddr (D.areaAt (.tab t))

/-! ### The key's table

It follows the 32 words of the key's header. -/

/-- The address of word `i` of the constant table. -/
def constAddr (i : Nat) : Nat := D.A.vk + 32 * (32 + i)

/-- **The address of a coefficient list.** -/
def runAddr (c : RunKind × List (Fr p)) : Nat :=
  D.constAddr (offsetOf (fun c => c.2.length) D.P.runs c)

/-- **The address of a constant of the table.** The constants follow the coefficient lists. -/
def poolAddr (c : Fr p) : Nat :=
  D.constAddr ((D.P.runs.map (·.2.length)).sum + D.P.pool.idxOf c)

end Placed

end Midfall.Gen.Direct
