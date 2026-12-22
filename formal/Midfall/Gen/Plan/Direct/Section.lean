import Midfall.Gen.Plan.Direct.Functions

/-!
# Midfall.Gen.Plan.Direct.Section: the section of the direct quotient

## Purpose
The lines of the main block that compute the quotient's numerator with the functions of
`Direct.Functions`. They set the sums to zero, make the vectors and the table of powers of `y`, call
the functions in the order of the identities, and store the result. Layer 3 (`Gen`) of SPEC §5.3;
design: ADR 0009.

## Main definitions
* `zeroPC`: the sums start at 0.
* `runLens`, `copyPC`: a vector whose limbs are apart is copied.
* `powersPC`: the table of the powers of `y`.
* `shiftPC`, `tablePC`: a shifted vector, a table of products.
* `gatesPC`: the calls of the gates, with what each gate needs before its first one.
* `Families`: the functions of the other identities.
* `sectionPC`: **the section**.

## The order
The powers of `y` and the copied vectors come first. A shifted vector or a table of products is made
before the first identity of the gate that needs it; a shifted vector of several gates, before the
first of them. The order of the calls does not matter for the sums, because each identity has its
own power of `y`; it is the order of the Rust verifier.

## Main statements
None (definitions only).

## Proof strategy
The section is a list of statements, and each writes words that no later one but the sums' writes.
So what a statement has written is still there for all later ones; the proofs need one statement
for each line of this file and then only compose them.

## Assumptions
The word after the last bucket is the main accumulator (`LayoutPlan.quotientTmp`).

## Not covered
Some comment lines of the section speak of tests that the Rust generator makes for each circuit.
They are printed because the text is Rust's. The generator here has a theorem in the place of
these tests.

## References
Rust: `src/lowering/quotient_numerator/direct/emit.rs` lines 780-1130 and `layout.rs` lines 155-200
on the branch `quotient-hybrid`, commit `d5a7e306`. PLAN §3, decision 107;
`docs/adr/0009-the-direct-quotient-is-a-proved-option.md`.
-/
set_option autoImplicit false

namespace Midfall.Gen.Direct
open Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2 Midfall.Gen.Quotient

/-- `for { let i := 0 } lt(i, 32·n) { i := add(i, 0x20) } { … }`: a loop over `n` words. -/
def wordLoop (i : String) (n : Nat) (body : Nat → List PCode) (lay : ForLayout := .line) : PCode :=
  .forN n [.letE i (pd 0)] (.op2 .lt (pv i) (pm (32 * n)))
    (fun _ => [.assign i (padd (pv i) (pm 0x20))]) body lay

/-- `a`, or `add(a, 32·i)` for `i > 0`. -/
def plusWords (a : PExpr) (i : Nat) : PExpr := if i = 0 then a else padd a (pm (32 * i))

/-- **The lengths of the runs of neighbours**: how often in a row the next address is 32 more. -/
def runLens : List Nat → List Nat
  | [] => []
  | [_] => [1]
  | a :: b :: as => match runLens (b :: as) with
      | n :: ns => if b = a + 32 then (n + 1) :: ns else 1 :: n :: ns
      | [] => [1]

/-- A function of the section gets the modulus from the variable `q_r`. -/
def callPC (f : PFn) : PCode := .call false [] f.name [pv "q_r"] (toACodeL f.body)

section
variable {p : ℕ} (D : Placed p)

/-! ### Before the identities -/

/-- **All sums start at 0** (Rust `quotient_block`): the buckets and the main accumulator after them
    in one loop. -/
def zeroPC : PCode :=
  let n := D.P.cols.length
  if n = 0 then .store (pn "Q_MAIN_ACC" D.A.numer) "numer" 0 (pd 0)
  else .pre [c' s!"Selector buckets Q_BUCKET_0..{n - 1} and Q_MAIN_ACC (adjacent) start at zero."]
    (wordLoop "q_o" (n + 1) (fun i =>
      [.store (padd (pn "Q_BUCKET_0" D.A.sel) (pv "q_o")) (if i < n then "sel" else "numer")
        (if i < n then i else 0) (pd 0)]) .flat)

/-- The name of a vector as an address. -/
def vecPX (v : Limbs (Fr p)) : PExpr := pn (D.P.vecName v) (D.vecAddr v)

/-- The name of an evaluation as an address. -/
def readPX (s : Read) : PExpr := pn s.name (D.addr s)

/-- **`n` limbs of a vector, from limb `i` on**, to their place in the copy. -/
def copyRunPC (v : Limbs (Fr p)) (i n : Nat) : PCode :=
  let x := D.P.vecName v
  let k := D.areaAt (.vec v) + i
  let src := v.read i
  if n = 1 then .post 3 s!"{x}[{i}] = {src.sym}"
    (.store (plusWords (vecPX D v) i) "msm" k (.load (readPX D src) "data" (D.dataAt src)))
  else .post 3 s!"{x}[{i}..{i + n - 1}] = {src.sym}..{(v.read (i + n - 1)).sym}"
    (.copyM (plusWords (vecPX D v) i) "msm" k (readPX D src) "data" (D.dataAt src) n .hexMin)

/-- **The copy of a vector**: limbs that are neighbours in the evaluation table are copied
    together (Rust `copy_runs`). -/
def copyPC (v : Limbs (Fr p)) : List PCode :=
  let ns := runLens ((List.range v.len).map fun i => D.addr (v.read i))
  ns.zipIdx.map fun n => copyRunPC D v (ns.take n.2).sum n.1

/-- All copies. -/
def copiesPC : List PCode :=
  prePC [c' "Limb views: these vectors' limbs are not adjacent in the evaluation table, so they \
       are",
    c' "copied once into adjacent words (the other vectors are read in place)."]
    (D.copied.flatMap (copyPC D))

/-- **The powers of `y`**: `Y_POW[k] := y^k` for all `k < m`. -/
def powersPC : PCode :=
  let q := pv "q_p"
  .pre [c' "Y_POW[k] = y^k for k in [0, m)   (Rust: y_pow = ONE; ...; y_pow *= y)."]
    (.block [.letE "q_y_pow" (pd 1),
      .forN D.P.m [.letE "q_p" (pn "Y_POW_MPTR" D.A.spow)]
        (.op2 .lt q (pm (D.A.spow + 32 * D.P.m))) (fun _ => [.assign "q_p" (padd q (pm 0x20))])
        (fun k => [.store q "spow" k (pv "q_y_pow"),
          .assign "q_y_pow" (pmulmod (pv "q_y_pow") (pv "y") (pv "q_r"))]) .line])

/-! ### The gates -/

/-- **A shifted vector**: `v[i] := x[i] + shift`. -/
def shiftPC (v : Limbs (Fr p)) : PCode :=
  let c := v.shift.getD 0
  let i := pv "q_i"
  .pre [c' (note s!"{D.P.vecName v} = {v.describe}: shifted limbs x_i + shift (as norm.rs \
      `shifted_x`), shift = {symConst c}")]
    (wordLoop "q_i" v.len fun k =>
      [.store (padd (vecPX D v) i) "msm" (D.areaAt (.vec v) + k)
        (paddmod (.load (padd (vecPX D v.base) i) (D.limbAt v.base k).1 (D.limbAt v.base k).2)
          (constPX D c) (pv "q_r"))])

/-- **A table of products**: a call of the helper. -/
def tablePC (t : Nat × Limbs (Fr p) × Limbs (Fr p)) : PCode :=
  let (g, x, y) := t
  .pre [c' (note s!"{tableName t} = pair_wise_prod({D.P.vecName x}, {D.P.vecName y}) summed by \
      i+j, shared by the polynomials of gate {g}")]
    (.call false [] (productName D x.len y.len)
      [pn (tableName t) (D.tableAddr t), vecPX D x, vecPX D y]
      (toACodeL (productBody D x.len y.len (D.tableAt t) (D.limbAt x) (D.limbAt y))))

/-- The shifted vectors that gate `g` needs and no gate before it. -/
def shiftsOf (g : Nat) : List (Limbs (Fr p)) :=
  D.P.shifted.filter fun v =>
    (D.P.gates.find? fun h => h.expr.sumVecs.contains v).map (·.gate) = some g

/-- **What gate `g` needs before its first identity** (Rust `schedule`). -/
def beforeGate (g : Nat) : List PCode :=
  (shiftsOf D g).map (shiftPC D) ++ (D.P.tables.filter (·.1 = g)).map (tablePC D)

/-- **The calls of the gates' identities**, each with its number. The first identity of a gate comes
    after what the gate needs, and after a comment with its name. `last` is the gate of the identity
    before, if there is one. -/
def gatesPC (last : Option Nat) : List (GateFn (Fr p) × Nat) → List PCode
  | [] => []
  | (g, j) :: gs =>
      let call := callPC (identityPF D j g)
      (if last = some g.gate then [call]
        else prePC [c' (note s!"cs.gates()[{g.gate}] \"{g.gateName}\"")]
          (beforeGate D g.gate ++ [call])) ++ gatesPC (some g.gate) gs

/-! ### The section -/

/-- The comment before the section. The numbers are those of the identities. -/
def sectionTrivia : List Trivia :=
  let n := D.P.counts
  [c' "===============================================================",
   c' "Batched identity numerator / linearization target (QuotientLowering::Direct).",
   c' "",
   c' "Rust source of truth:",
   c' "  proofs/src/plonk/mod.rs::partially_evaluate_identities: identity stream in the order",
   c' s!"    gates -> permutation -> lookups -> trash, m = {D.P.m} identities ({D.P.gates.length} \
      gate, {n.perm} permutation, {n.lookup} lookup, {n.trash} trash)",
   c' "  proofs/src/plonk/linearization/verifier.rs::compute_linearization_commitment:",
   c' "    identity j carries y^(m-1-j); Some(col) identities go to the selector bucket of col, \
        None",
   c' "    identities are summed and negated into expected_eval (QUOTIENT_EVAL_MPTR).",
   c' "Every gate identity is one function q_identity_<j> (header: j, source gate/polynomial, \
        bucket,",
   c' "weight) whose body is the gate's Expression tree written node by node; sub-trees \
        recognised as",
   c' "sum_exprs / pair_wise_prod sums are helper calls, each preceded by its terms. At code",
   c' "generation, the lowered gate IR was checked against Expression::evaluate at random points",
   c' "(IR translation validation, not this Yul), and every fold below (gate functions and family",
   c' "loops) was checked against the identity manifest: each j once, weight Y_POW[m-1-j], its \
        bucket.",
   c' "==============================================================="]

/-- **The value the linearized commitment opens to**: minus the main sum. -/
def resultPC : PCode :=
  .pre [c' "Rust: `None => expected_eval -= eval`."]
    (.store (pn "QUOTIENT_EVAL_MPTR" D.A.quotEval) "data" (dataIx D.A.dataBase D.A.quotEval)
      (paddmod (pd 0) (.op2 .sub (pv "q_r") (.load (pn "Q_MAIN_ACC" D.A.numer) "numer" 0))
        (pv "q_r")))

/-- **The section** (Rust `quotient_block`). `fams` are the functions of the permutation argument,
    the lookups and the trash arguments, those that the circuit has. -/
def sectionPC (fams : List PFn) : PCode :=
  .pre (sectionTrivia D) (.block (
    [.letE "y" (.load (pn "Y_MPTR" D.A.y) "data" (dataIx D.A.dataBase D.A.y)),
     .pre [c' "r is stored once and read back below, so that it is a run-time value inside the \
         section",
       c' "(a DUP / one mload) rather than a 32-byte literal re-materialised at every use."]
       (.store (pn "Q_R_MPTR" (D.msmAddr 1)) "msm" 1 (pv "r")),
     zeroPC D] ++
    copiesPC D ++
    [loadR D "q_r", powersPC D] ++
    prePC [c' "Identities in Rust stream order."] 
      (gatesPC D none D.P.gates.zipIdx ++ fams.map callPC ++ [resultPC D])))

end

end Midfall.Gen.Direct
