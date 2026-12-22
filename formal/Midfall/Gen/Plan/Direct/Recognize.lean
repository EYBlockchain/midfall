import Midfall.Gen.Plan.Direct.Program
import Midfall.Gen.Plan.Quotient.Gate

/-!
# Midfall.Gen.Plan.Direct.Recognize: the two shapes in the gates

## Purpose
The second pass of the direct quotient. The first one is `lowerN`, which the interpreter's quotient
has too: it reads a gate polynomial and checks its queries. This one finds the sums that the
foreign-field circuits build with `sum_exprs`, and writes each as one leaf:

* `c₀ · v₀ + c₁ · v₁ + …` over neighbouring advice columns `v` at one rotation becomes
  `DExpr.sum`;
* `∑ c(i,j) · x[i] · y[j]`, where the coefficient depends only on `i + j`, becomes `DExpr.pairs`.

Everything else stays as it is, node by node.

## Main definitions
* `Term`, `classify`, `chainTerms`: a sum as a list of terms.
* `Span`, `suggested`, `bases`: the vectors, found from all gates together.
* `linearCoeffs`, `pairCoeff`, `degreeCoeffs`: the coefficients.
* `matchSum`: one sum as a leaf, if it has one of the shapes.
* `recognize`: the pass on one polynomial.
* `program`: the pass on a constraint system.

## Main statements
None here. `Midfall.Proofs.Algebra.Stages.Direct.Recognize` proves that `recognize` does not change
the value of a polynomial.

## Proof strategy
The coefficients are defined so that the proof needs no search. The coefficient of `v[i]` is the
**sum** of the coefficients of all terms with that column. If every column of the terms lies in the
vector, then the sum over the terms is the sum over the vector, whatever the terms are. Rust also
demands that the columns increase strictly, so each appears once; this decides when the shape is
used, and the value does not depend on it. For products, the test that `c(i,j)` is the coefficient
for the degree `i + j` is made for all `i` and `j`.

The vectors are only a suggestion. Nothing about them is trusted: `matchSum` tests for each sum that
its columns lie in the vector.

## Assumptions
None.

## References
Rust `proofs/solidity-verifier/src/lowering/quotient_numerator/direct/mod.rs` (branch
`quotient-hybrid`): `chain_terms`, `classify`, `Recognizer`.
`docs/adr/0009-the-direct-quotient-is-a-proved-option.md`.
-/
set_option autoImplicit false

namespace Midfall.Gen.Direct
open Midfall.Ir.Qvm Midfall.Halo2 Midfall.Gen.Quotient

/-! ### A sum as a list of terms -/

/-- **A term of a sum**, with its coefficient. -/
inductive Term (F : Type)
  /-- `c · a`, or `c · (a + s)`, for an advice column `a`. -/
  | limb (c : F) (col : Nat) (rot : Int) (shift : Option F)
  /-- `c · (a · b)` for two advice columns. -/
  | pair (c : F) (x : Nat × Int) (y : Nat × Int)
  deriving DecidableEq, Repr

/-- `a + s` for an advice column `a` and a constant `s` (Rust `shifted_limb`): column, rotation,
    constant. -/
def shiftedLimb : NExpr → Option (Nat × Int × Nat)
  | .sum (.col .advice c rot _) (.const s) => some (c, rot, s)
  | _ => none

/-- **The terms of a sum**, in order (Rust `chain_terms`): the left operand is taken apart again,
    the right one is a term. A column plus a constant is one term. -/
def chainTerms : NExpr → List NExpr
  | .sum a b => if (shiftedLimb (.sum a b)).isSome then [.sum a b] else chainTerms a ++ [b]
  | e => [e]

section
variable {F : Type} [CommRing F] [DecidableEq F]

/-- A term without its coefficient `c`. -/
def classifyInner (c : F) : NExpr → Option (Term F)
  | .col .advice col rot _ => some (.limb c col rot none)
  | .prod (.col .advice x rx _) (.col .advice y ry _) => some (.pair c (x, rx) (y, ry))
  | e => (shiftedLimb e).map fun s => .limb c s.1 s.2.1 (some (s.2.2 : F))

/-- **What a term is**, if it is one of the two kinds (Rust `classify`). Without a constant in
    front, the coefficient is 1. -/
def classify : NExpr → Option (Term F)
  | .prod (.const c) x => classifyInner (c : F) x
  | e => classifyInner 1 e

/-- All terms of a sum, if there are at least three and each is one of the two kinds. -/
def sumTerms (e : NExpr) : Option (List (Term F)) :=
  let ts := chainTerms e
  if ts.length < 3 then none else ts.mapM classify

/-! ### The vectors -/

/-- **Neighbouring columns at one rotation**: the columns from `lo` to `hi`. -/
structure Span where
  /-- The rotation. -/
  rot : Int
  /-- The first column. -/
  lo : Nat
  /-- The last column. -/
  hi : Nat
  deriving DecidableEq, Repr

/-- The order of spans: by rotation, then by first and last column. -/
def Span.le (a b : Span) : Bool :=
  a.rot < b.rot || (a.rot == b.rot && (a.lo < b.lo || (a.lo == b.lo && a.hi ≤ b.hi)))

/-- The span of a list of columns, if it has one and all are at the same rotation. -/
def spanOf : List (Nat × Int) → Option Span
  | [] => none
  | c :: cs =>
      if cs.all (·.2 = c.2) then
        some ⟨c.2, cs.foldl (fun m x => min m x.1) c.1, cs.foldl (fun m x => max m x.1) c.1⟩
      else none

/-- The column of a term with one column. -/
def Term.col? : Term F → Option (Nat × Int)
  | .limb _ c rot _ => some (c, rot)
  | .pair .. => none

/-- The columns of a term with two. -/
def Term.cols? : Term F → Option ((Nat × Int) × (Nat × Int))
  | .limb .. => none
  | .pair _ x y => some (x, y)

/-- The two spans of a sum of products (Rust `pair_chain_extent`). -/
def pairSpans (ts : List (Term F)) : Option (List Span) := do
  let cs ← ts.mapM Term.cols?
  return [← spanOf (cs.map (·.1)), ← spanOf (cs.map (·.2))]

/-- The span of a sum over columns, some of which may be shifted (Rust `linear_chain_extent`). -/
def linearSpan (ts : List (Term F)) : Option Span := do spanOf (← ts.mapM Term.col?)

variable (F) in
/-- **The spans that a polynomial suggests** (Rust `discover_vectors`): those of its sums of
    products, then those of its sums over columns. A sum of one of the two kinds is not looked into
    further. -/
def suggested : NExpr → List Span × List Span
  | .sum a b =>
      let ts : List (Term F) := (sumTerms (.sum a b)).getD []
      match pairSpans ts, linearSpan ts with
      | some s, _ => (s, [])
      | none, some s => ([], [s])
      | none, none => ((suggested a).1 ++ (suggested b).1, (suggested a).2 ++ (suggested b).2)
  | .prod a b => ((suggested a).1 ++ (suggested b).1, (suggested a).2 ++ (suggested b).2)
  | .neg a | .scaled a _ => suggested a
  | _ => ([], [])

end

/-- Spans in order, those that overlap made one (Rust `merge_ranges`). -/
def mergeSpans (ss : List Span) : List Span :=
  ((ss.mergeSort Span.le).foldl (fun acc s => match acc with
    | l :: acc => if l.rot = s.rot ∧ s.lo ≤ l.hi then { l with hi := max l.hi s.hi } :: acc
        else s :: l :: acc
    | [] => [s]) []).reverse

/-- **The vectors of a circuit**: the merged spans of the sums of products; the merged spans of
    the other sums, where they have no column in common with the first ones. Only spans of two
    columns or more count, all with an evaluation at the rotation (`queried`). -/
def bases (F : Type) [CommRing F] [DecidableEq F] (queried : Nat → Int → Bool)
    (es : List NExpr) : List (Limbs F) :=
  let s := es.map (suggested F)
  let ps := mergeSpans (s.flatMap (·.1))
  let ls := (mergeSpans (s.flatMap (·.2))).filter fun l =>
    ps.all fun p => p.rot ≠ l.rot || l.hi < p.lo || p.hi < l.lo
  (((ps ++ ls).mergeSort Span.le).filter fun s =>
    s.lo < s.hi && (List.range (s.hi + 1 - s.lo)).all fun i => queried (s.lo + i) s.rot).map
      fun s => ⟨s.rot, s.lo, s.hi + 1 - s.lo, none⟩

/-! ### The coefficients -/

section
variable {F : Type} [CommRing F] [DecidableEq F]

/-- The column `c` at the rotation `rot` is limb `i` of the vector, for some `i`. -/
def Limbs.has (v : Limbs F) (c : Nat × Int) : Bool :=
  c.2 = v.rot && v.first ≤ c.1 && c.1 < v.first + v.len

/-- The first vector that has all the columns (Rust `find_vector`). -/
def findVec (bs : List (Limbs F)) (cs : List (Nat × Int)) : Option (Limbs F) :=
  bs.find? fun v => v.shift.isNone && cs.all v.has

/-- **The coefficients over a vector**: for each limb the sum of the coefficients of the terms with
    its column, 0 if there is none. -/
def linearCoeffs (v : Limbs F) (ts : List (F × Nat)) : List F :=
  (List.range v.len).map fun i => ((ts.filter (·.2 = v.first + i)).map (·.1)).sum

/-- **The coefficient of `x[i] · y[j]`**: the sum of those of the terms with the two columns. -/
def pairCoeff (x y : Limbs F) (ts : List (F × Nat × Nat)) (i j : Nat) : F :=
  ((ts.filter fun t => t.2.1 = x.first + i ∧ t.2.2 = y.first + j).map (·.1)).sum

/-- **The coefficients by degree**: entry `t` is the coefficient of one of the products
    `x[i] · y[j]` with `i + j = t`. -/
def degreeCoeffs (x y : Limbs F) (ts : List (F × Nat × Nat)) : List F :=
  (List.range (x.len + y.len - 1)).map fun t =>
    let j := min t (y.len - 1)
    pairCoeff x y ts (t - j) j

/-- Every element is smaller than the next. -/
def increasing {α : Type} (lt : α → α → Bool) (l : List α) : Bool :=
  (l.zip l.tail).all fun p => lt p.1 p.2

/-- A sum over columns as a leaf: all terms at one rotation and with the same shift, in the order of
    the columns, inside one vector. -/
def matchLinear (bs : List (Limbs F)) (ts : List (F × Nat × Int × Option F)) :
    Option (DExpr F) := do
  let shift := (← ts.head?).2.2.2
  guard (ts.all (·.2.2.2 = shift))
  let v ← findVec bs (ts.map fun t => (t.2.1, t.2.2.1))
  guard (increasing (· < ·) (ts.map (·.2.1)))
  return .sum (linearCoeffs v (ts.map fun t => (t.1, t.2.1))) { v with shift }

/-- A sum of products as a leaf: the first factors in one vector, the second ones in another, the
    pairs in order, and the coefficient of every pair the one for its degree. -/
def matchPairs (bs : List (Limbs F)) (ts : List (F × (Nat × Int) × (Nat × Int))) :
    Option (DExpr F) := do
  let x ← findVec bs (ts.map (·.2.1))
  let y ← findVec bs (ts.map (·.2.2))
  let ts := ts.map fun t => (t.1, t.2.1.1, t.2.2.1)
  guard (increasing (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)) (ts.map (·.2)))
  let cs := degreeCoeffs x y ts
  guard ((List.range x.len).all fun i => (List.range y.len).all fun j =>
    cs[i + j]? = some (pairCoeff x y ts i j))
  return .pairs cs x y

/-- A term with one column, as `matchLinear` wants it. -/
def Term.limb? : Term F → Option (F × Nat × Int × Option F)
  | .limb c col rot s => some (c, col, rot, s)
  | .pair .. => none

/-- A term with two columns, as `matchPairs` wants it. -/
def Term.pair? : Term F → Option (F × (Nat × Int) × (Nat × Int))
  | .pair c x y => some (c, x, y)
  | .limb .. => none

/-- **A sum as a leaf**, if it has one of the two shapes (Rust `match_call`). -/
def matchSum (bs : List (Limbs F)) (e : NExpr) : Option (DExpr F) := do
  let ts ← sumTerms (F := F) e
  match ts.mapM Term.limb? with
  | some ls => matchLinear bs ls
  | none => (ts.mapM Term.pair?).bind (matchPairs bs)

/-! ### The pass -/

/-- The evaluation or challenge that a query names. -/
def readOf (k : ColKind) (c : Nat) (rot : Int) : Read :=
  match k with
  | .advice => .advice c rot
  | .fixed => .fixed c rot
  | .instance => .inst c rot
  | .challenge => .challenge c

/-- **The pass** (Rust `Recognizer::lower`): a sum of one of the two shapes becomes a leaf, the
    largest one first; everything else is copied. A scaled expression is a product. -/
def recognize (bs : List (Limbs F)) : NExpr → DExpr F
  | .const c => .const (c : F)
  | .selector _ => .one
  | .col k c rot _ => .read (readOf k c rot)
  | .neg a => .neg (recognize bs a)
  | .sum a b => (matchSum bs (.sum a b)).getD (.add (recognize bs a) (recognize bs b))
  | .prod a b => .mul (recognize bs a) (recognize bs b)
  | .scaled a c => .mul (recognize bs a) (.const (c : F))

end

/-! ### A constraint system -/

section
variable {p : ℕ} (cs : ConstraintSystem (Fr p)) (L : QLayout)

/-- **The gate polynomials**, in the order of the identities, as the first pass gives them; with
    each, the numbers of its gate and of the polynomial in the gate, the gate, and the target. -/
def gatePolys : Except CError (List (Nat × Nat × Gate (Fr p) × Target × NExpr)) := do
  let gs ← cs.gates.toList.zipIdx.mapM fun g => do
    let t ← targetOf (selectorCols cs) g.1
    g.1.polys.toList.zipIdx.mapM fun e => do
      .ok (g.2, e.2, g.1, t, ← liftQ (lowerN cs L e.1))
  .ok gs.flatten

/-- **The program of a constraint system** (Rust `DirectQuotientProgram::build`). -/
def program (deg : Nat) : Except CError (DProgram (Fr p)) := do
  let gs ← gatePolys cs L
  let bs := bases (Fr p) (fun c rot => cs.adviceQueries.any fun q => q.1.index == c &&
    q.2.int == rot) (gs.map (·.2.2.2.2))
  .ok {
    gates := gs.map fun g => {
      gate := g.1, poly := g.2.1, gateName := g.2.2.1.name
      constraint := g.2.2.1.constraintNames[g.2.1]?.getD ""
      target := g.2.2.2.1, expr := recognize bs g.2.2.2.2 }
    counts := ← countsOf cs deg
    cols := selectorCols cs
    bases := bs }

end

end Midfall.Gen.Direct
