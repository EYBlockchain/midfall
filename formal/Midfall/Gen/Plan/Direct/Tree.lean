import Midfall.Gen.Plan.Direct.Comment
import Midfall.Gen.Print

/-!
# Midfall.Gen.Plan.Direct.Tree: from an expression to the lines of a function

## Purpose
The third pass of the direct quotient's compiler: a gate polynomial (`DExpr`) becomes assignments to
the variables `e`, `t1`, `t2`, …. A small expression is written in one line, as it is; a large one
is taken apart, and its parts are computed first. Layer 3 (`Gen`) of SPEC §5.3; design: ADR 0009.

## Main definitions
* `DExpr.strip`: a factor 1 is left out.
* `DExpr.size`, `DExpr.small`: what is written in one line.
* `HelperCall`, `callOf`: the call of a helper for one of the two shapes of sums.
* `px`: an expression as Yul. A call in it is the variable `hole`.
* `lineOf`: an assignment with its comments.
* `gen`: **the pass**.

## Emitted Yul
For `f0 · (a0 · a1 - ∑ cs[i] · v[i])`, which has more than seven nodes:

    // sum_exprs(COEFF_RUN_0, LIMBS_A0_A3) = 1*a0 + …
    let e := addmod(mulmod(mload(EV_A0), mload(EV_A1), r), sub(r, sum_exprs(…)), r)   // e = …
    e := mulmod(mload(EV_F0), e, r)                                                   // e = f0 * e

## Main statements
None (definitions only). `Midfall.Proofs.Algebra.Stages.Direct.Tree` proves that the lines give
`e` the value of the expression.

## Proof strategy
`gen` is one recursion on the expression. `k` is the number of the variable it writes; those before
it are not written. So the proof is one induction, with the statement: the lines leave the value in
variable `k` and do not change the variables below `k`.

A line has at most one call, because a call counts as four nodes and a line has at most seven. The
statement form `PCode.withCall` is made for that.

## Assumptions
None.

## Not covered
Nothing.

## References
Rust: `src/lowering/quotient_numerator/direct/emit.rs` lines 27-330 on the branch `quotient-hybrid`,
commit `d5a7e306`. PLAN §3, decision 107;
`docs/adr/0009-the-direct-quotient-is-a-proved-option.md`.
-/
set_option autoImplicit false

namespace Midfall.Gen.Direct
open Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2 Midfall.Gen.Quotient

/-! ### The size of an expression -/

section
variable {F : Type} [CommRing F] [DecidableEq F]

/-- The expression is written as `1`. -/
def DExpr.isOne : DExpr F → Bool
  | .one => true
  | .const c => c = 1
  | _ => false

/-- **Without factors 1**: `1 · a` and `a · 1` become `a`. -/
def DExpr.strip : DExpr F → DExpr F
  | .neg a => .neg a.strip
  | .add a b => .add a.strip b.strip
  | .mul a b => if a.isOne then b.strip else if b.isOne then a.strip else .mul a.strip b.strip
  | e => e

/-- The number of nodes and the depth. A call counts as four nodes. -/
def DExpr.size : DExpr F → Nat × Nat
  | .const _ | .one | .read _ => (1, 0)
  | .sum .. | .pairs .. => (4, 1)
  | .neg a => (a.size.1 + 1, a.size.2 + 1)
  | .add a b | .mul a b => (a.size.1 + b.size.1 + 1, max a.size.2 b.size.2 + 1)

/-- **The expression is written in one line**: at most seven nodes, at most three levels. -/
def DExpr.small (e : DExpr F) : Bool := e.size.1 ≤ 7 && e.size.2 ≤ 3

end

/-! ### The helpers -/

/-- `mload(a)`, or `mload(add(a, 32·i))` for word `i` after the first; the word is number `n` of the
    region `r`. -/
def wordPX (a : String) (i : Nat) (r : RegionName) (n : Nat) : PExpr :=
  .load (if i = 0 then pv a else padd (pv a) (pm (32 * i))) r n

/-- The same for a word of the key's table, of value `w`. -/
def romPX (a : String) (i w : Nat) : PExpr :=
  .rom .word (if i = 0 then pv a else padd (pv a) (pm (32 * i))) w

/-- **What stands before the body of a helper**: a call of the helper itself that is never made
    (Rust `barrier`). It makes the function recursive, so solc keeps it as one function. `x` is a
    parameter that is an address, so it is not 0. -/
def barrierPC (x : String) (rets : List String) (f : String) (args : List String) : PCode :=
  .pre [c' "Never taken (the first operand is a non-zero memory pointer). The dead self call makes",
        c' "the function recursive, which keeps solc from inlining or cloning it per call site."]
    (.ifNZ (.op1 .iszero (pv x)) [.call false rets f (args.map pv) [], .leave] true)

section
variable {p : ℕ} (D : Placed p)

/-- `let r := mload(Q_R_MPTR)`: the modulus, from the word where the section has put it. -/
def loadR (x : String) : PCode := .letE x (.load (pn "Q_R_MPTR" (D.msmAddr 1)) "msm" 1)

/-- **`s := ∑ c_i · x_i`**: one line for each term. -/
def dotPC (ts : List (PExpr × PExpr)) : List PCode :=
  ts.zipIdx.map fun t =>
    let m := pmulmod t.1.1 t.1.2 (pv "r")
    .assign "s" (if t.2 = 0 then m else paddmod (pv "s") m (pv "r"))

/-- **The body of `sum_exprs`**, for the coefficients `cs` and a vector whose limb `i` is the word
    `at i`. -/
def sumBody (cs : List (Fr p)) (at' : Nat → RegionName × Nat) : List PCode :=
  barrierPC "coeffs" ["s"] (sumName D cs.length) ["coeffs", "exprs"] :: loadR D "r" ::
    dotPC (cs.zipIdx.map fun c =>
      (romPX "coeffs" c.2 c.1.val, wordPX "exprs" c.2 (at' c.2).1 (at' c.2).2))

/-- **The body of `sum_exprs_by_degree`**, for the coefficients `cs` and a table whose entry `i` is
    the word `msm[at i]`. -/
def degreeBody (cs : List (Fr p)) (at' : Nat → Nat) : List PCode :=
  barrierPC "coeffs" ["s"] (degreeName D cs.length) ["coeffs", "t"] :: loadR D "r" ::
    dotPC (cs.zipIdx.map fun c => (romPX "coeffs" c.2 c.1.val, wordPX "t" c.2 "msm" (at' c.2)))

/-- **A call of a helper that gives a value**, with the comment lines before it. -/
structure HelperCall where
  /-- The function. -/
  fn : String
  /-- The two operands: addresses. -/
  args : List PExpr
  /-- The function's body, with the words that this call reads. -/
  inst : List PCode
  /-- The comment. -/
  notes : List String

/-- The call for one of the two shapes of sums, in a polynomial of gate `g`. -/
def callOf (g : Nat) : DExpr (Fr p) → List HelperCall
  | .neg a => callOf g a
  | .add a b | .mul a b => callOf g a ++ callOf g b
  | .sum cs v => [{
      fn := sumName D cs.length
      args := [pn (D.P.runName (.linear, cs)) (D.runAddr (.linear, cs)),
        pn (D.P.vecName v) (D.vecAddr v)]
      inst := sumBody D cs (D.limbAt v)
      notes := sumNote D cs v }]
  | .pairs cs x y => [{
      fn := degreeName D cs.length
      args := [pn (D.P.runName (.byDegree, cs)) (D.runAddr (.byDegree, cs)),
        pn (tableName (g, x, y)) (D.tableAddr (g, x, y))]
      inst := degreeBody D cs (D.tableAt (g, x, y))
      notes := pairsNote D g cs x y }]
  | _ => []

/-! ### Expressions -/

/-- The variable that stands for the call in a line. It is not in the contract. -/
def hole : String := "q_call"

/-- **A constant**: a word of the key's table, or a small one by name (Rust `const_yul`). -/
def constPX (c : Fr p) : PExpr :=
  if DProgram.pooled c then .rom .word (pn (D.P.constName c) (D.poolAddr c)) c.val
  else pn (D.P.constName c) c.val

/-- **An expression in one line** (Rust `TreeEmitter::expr`). -/
def px : DExpr (Fr p) → PExpr
  | .const c => constPX D c
  | .one => pd 1
  | .read s => .load (pn s.name (D.addr s)) "data" (D.dataAt s)
  | .neg a => .op2 .sub (pv "r") (px a)
  | .add a b => paddmod (px a) (px b) (pv "r")
  | .mul a b => pmulmod (px a) (px b) (pv "r")
  | .sum .. | .pairs .. => pv hole

/-! ### Lines -/

/-- Variable number `k`. -/
def reg (k : Nat) : String := if k = 0 then "e" else idxName "t" k

/-- **Lines, and the number of variables that they leave declared**, given the number before. -/
abbrev Lines := Nat → List PCode × Nat

/-- One after the other. -/
def Lines.then (a b : Lines) : Lines := fun d =>
  let x := a d
  let y := b x.2
  (x.1 ++ y.1, y.2)

/-- **`reg k := e`**, with a `let` if the variable is new (Rust `TreeEmitter::assign`). `calls` is
    the call in `e`, if there is one. The comment `s` starts in column 100, or one space after a
    longer line. -/
def lineOf (k : Nat) (e : PExpr) (s : String) (calls : List HelperCall := []) : Lines := fun d =>
  let new : Bool := d ≤ k
  let c : PCode := match calls with
    | [] => if new then .letE (reg k) e else .assign (reg k) e
    | h :: _ => .withCall new (reg k) hole e h.fn h.args (toACodeL h.inst)
  let width := ((linesL 4 c.toCst).headD "").length
  ([.pre (calls.flatMap fun h => h.notes.map fun t => c' (note t))
     (.post (100 - width + 1) (note s) c)], max d (k + 1))

/-- **`reg k := a ∘ b`** for a sum or a product `o` of two expressions, one of which at least is not
    small (Rust `TreeEmitter::gen`). `la` and `lb` are the lines of the operands for a given
    variable; `sgn` is the operator in a formula. -/
def binary (g : Nat) (o : Op3) (sgn : String) (a b : DExpr (Fr p)) (la lb : Nat → Lines)
    (k : Nat) : Lines :=
  let op (x y : PExpr) : PExpr := .op3 o x y (pv "r")
  let e := reg k
  if b.small then
    (la k).then (lineOf k (op (pv e) (px D b))
      (if o = .addmod then plus (sym D g b) else "* " ++ par (sym D g b)) (callOf D g b))
  else if a.small then
    (lb k).then (lineOf k (op (px D a) (pv e)) s!"{e} = {par (sym D g a)} {sgn} {e}" (callOf D g a))
  else
    let t := reg (k + 1)
    ((la k).then (lb (k + 1))).then (lineOf k (op (pv e) (pv t)) s!"{e} = {e} {sgn} {t}")

/-- `reg k := a - b` for a large `b`. -/
def difference (la lb : Nat → Lines) (k : Nat) : Lines :=
  let e := reg k
  let t := reg (k + 1)
  ((la k).then (lb (k + 1))).then
    (lineOf k (paddmod (pv e) (.op2 .sub (pv "r") (pv t)) (pv "r")) s!"{e} = {e} - {t}")

/-- **The pass**: lines that leave the value of the expression, a polynomial of gate `g`, in
    variable `k` (Rust `TreeEmitter::gen`). -/
def gen (g : Nat) (e : DExpr (Fr p)) (k : Nat) : Lines :=
  if e.small then lineOf k (px D e) s!"{reg k} = {sym D g e}" (callOf D g e)
  else match e with
    | .neg a => (gen g a k).then
        (lineOf k (.op2 .sub (pv "r") (pv (reg k))) s!"{reg k} = -{reg k}")
    | .add a (.neg b) =>
        if (DExpr.neg b).small then
          binary D g .addmod "+" a (.neg b) (gen g a) (fun _ d => ([], d)) k
        else difference (gen g a) (gen g b) k
    | .add a b => binary D g .addmod "+" a b (gen g a) (gen g b) k
    | .mul a b => binary D g .mulmod "*" a b (gen g a) (gen g b) k
    | _ => fun d => ([], d)

end

end Midfall.Gen.Direct
