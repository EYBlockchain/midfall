import Midfall.Gen.Plan.Quotient.Fold
import Midfall.Ir.Blocks.Quotient.Emit

/-!
# Midfall.Gen.Plan.Quotient.Gate: from a gate's polynomial to the lines that compute it

## Purpose
A gate that is computed by generated Yul (the first gates of the circuit, and the native ones) is a
list of `let` lines, given to the builders as steps (`QStep`). This file computes the steps from the
polynomial: every query gets the memory word of its evaluation (`lowerN`), the emitter of
`Midfall.Ir.Blocks.Quotient.Emit` gives the lines, and chains of seven limbs become one call of a
helper. A gate that the interpreter computes is lowered by the same function, and the names of the
columns are forgotten (`lower`): Rust has two functions for the two (`evaluate_basic` and
`quotient_expr_from_expression`), with the same tests; here the tests and the errors are written
once. Layer 3 (`Gen`) of SPEC §5.3.

## Main definitions
* `evalWord`: the memory word that holds a column's evaluation.
* `lowerN`: **the lowering of a gate**: a constraint-system expression, each query with its word
  and its column. It is the only one: the emitter reads it, and the bytecode compiler reads it with
  the columns forgotten.
* `EvalWord.toQ`, `NExpr.toQ`, `lower`: the names forgotten; `lower` is `lowerN` followed by
  `NExpr.toQ`, the bytecode compiler's lowering.
* `mulBy`, `nextMul`, `summand`, `chain`, `fuseChain`, `fuseLimb7`: the fusion of seven-limb chains.
* `QStep.reads`, `unbound`: the names a step reads; the first one that no step before binds.
* `gateIdent`: **the identity of a gate**, its steps, its result and its target. `boundIdent`: the
  same, or an error when a line reads a name that is not bound.

## Example
With the coefficients `c1 … c6` of `q_limb7`, the lines

    let var0 := 0x100000000000000
    let var1 := mulmod(a_1, var0, r)
    let var2 := addmod(a_0, var1, r)
    …
    let var17 := mulmod(a_6, var16, r)
    let var18 := addmod(var14, var17, r)

become the six lines of the constants and `let var18 := q_limb7(a_0, a_1, a_2, a_3, a_4, a_5, a_6)`:
the products and the sums are gone, the other lines stay, before the call.

## Main statements
None (definitions only).

## Proof strategy
Not applicable here. The proofs are in `Midfall/Proofs/Quotient/`: `Names`, `Values` (the emitter),
`Fusion` (the chains), `Lines` (a gate's block stores the value the Reference verifier gives the
gate). They follow the shape of the code: what is computed, how it is named, what is fused.

## Assumptions
None. The layout must give the addresses at which the verifier stores the evaluations; that is a
hypothesis of the theorems.

## Not covered
Rust does not test that the names the fusion removes are not read later
(`docs/contract-improvements.md`, F20); it prints a contract that does not compile. Here that is
`CError.unbound`. No recorded circuit shows it.

## References
`src/lowering/quotient.rs` of `proofs/solidity-verifier` at the pin `33281c58`: 932-948,
1146-1274; `src/lowering/quotient_numerator/yul_emit.rs`: 830-852, 1024-1066, 1095-1110;
`src/lowering/quotient_numerator/vm/mod.rs`: 509-533, 2338-2455, 3659-3694. SPEC §7.4; PLAN §3
decisions 55 and 65.
-/
set_option autoImplicit false

namespace Midfall.Gen.Quotient
open Midfall.Ir.Qvm Midfall.Halo2

/-! ### The words of the queries -/

section
variable {p : ℕ} (cs : ConstraintSystem (Fr p)) (L : QLayout)

/-- **The word of column `c`'s evaluation at rotation `rot`**; none for a simple selector, whose
    value is 1 and which has no evaluation (Rust `eval_at`, `yul_emit.rs:830-852`, and the queries
    of `evaluate_basic`, 1024-1060). The evaluation of a public instance column is the word named
    `INSTANCE_EVAL_MPTR`. For a challenge, `c` is its number. -/
def evalWord (k : ColKind) (c : Nat) (rot : Int) : Except QError (Option EvalWord) :=
  let at' : Option Nat → Except QError (Option EvalWord)
    | some a => .ok (some (.at a))
    | none => .error (.missingEval c rot)
  match k with
  | .advice => at' (L.advice c rot)
  | .fixed => if cs.hasSimpleSelectorCol c then .ok none else at' (L.fixed c rot)
  | .instance =>
      if c < L.numCommitted then at' (L.committed c rot)
      else .ok (some (.sym "INSTANCE_EVAL_MPTR" (L.token instanceEvalToken)))
  | .challenge => match L.challenge c with
      | some a => .ok (some (.at a))
      | none => .error (.missingChallenge c)

/-- **A query**, with its word; the error `queryIndex` when its index is not the key's (`ok`). -/
def queryN (ok : Bool) (k : ColKind) (c : Nat) (rot : Int) : Except QError NExpr :=
  if ok then (evalWord cs L k c rot).map fun
    | some w => .col k c rot w
    | none => .selector c
  else .error (.queryIndex c rot)

/-- **The lowering of a gate expression**: the expression the emitter gets from a polynomial of
    the constraint system (Rust `evaluate_basic`, `yul_emit.rs:1024-1066`), and, with the columns
    forgotten, the one the bytecode compiler gets (`lower`). `cs` is the key's constraint system.

    * A query keeps its column and rotation, because the emitter names the variables after them,
      and gets the word that holds its evaluation (`evalWord`); a query of a simple selector's
      column is `.selector`, whose value is 1; a query of a public (not committed) instance column
      is the word `INSTANCE_EVAL_MPTR`.
    * A constant is given as its number below the modulus.
    * Nothing is simplified: Rust does not either.

    Difference from Rust: the test `isQuery`, see `QError.queryIndex`. -/
def lowerN : Expression (Fr p) → Except QError NExpr
  | .constant c => .ok (.const c.val)
  | .selector _ => .error .virtualSelector
  | .fixed q => queryN cs L (isQuery cs.fixedQueries q.index q.columnIndex q.rotation) .fixed
      q.columnIndex q.rotation.int
  | .advice q => queryN cs L (isQuery cs.adviceQueries q.index q.columnIndex q.rotation) .advice
      q.columnIndex q.rotation.int
  | .instance q => queryN cs L (isQuery cs.instanceQueries q.index q.columnIndex q.rotation)
      .instance q.columnIndex q.rotation.int
  | .challenge c => queryN cs L true .challenge c.index 0
  | .negated a => do
      let x ← lowerN a
      .ok (.neg x)
  | .sum a b => do
      let x ← lowerN a
      let y ← lowerN b
      .ok (.sum x y)
  | .product a b => do
      let x ← lowerN a
      let y ← lowerN b
      .ok (.prod x y)
  | .scaled a c => do
      let x ← lowerN a
      .ok (.scaled x c.val)

end

/-! ### The bytecode compiler's form -/

/-- **A word as an operand of the bytecode compiler**: by its address; the word `INSTANCE_EVAL_MPTR`
    is a token there (Rust `ptr_to_quotient_mem`, `vm/mod.rs:2433-2455`). -/
def _root_.Midfall.Ir.Qvm.EvalWord.toQ : EvalWord → QMem
  | .at a => .lit a
  | .sym _ _ => .token instanceEvalToken

/-- **An expression of the emitter, its columns forgotten**: the bytecode compiler's expression with
    the same words. A constant is the scalar of its number. A simple selector is the constant 1,
    because the linearization takes the selector out of the gate and the Reference verifier puts 1
    in its place (`Verifier.readFixedEvals`); `scaled a c` is the product of `a` and the constant
    `c`, in this order (Rust `vm/mod.rs:2338-2359`). -/
def _root_.Midfall.Ir.Qvm.NExpr.toQ (p : ℕ) : NExpr → QExpr (Fr p)
  | .const c => .const c
  | .selector _ => .const 1
  | .col _ _ _ w => .mem w.toQ
  | .neg a => .neg (a.toQ p)
  | .sum a b => .add (a.toQ p) (b.toQ p)
  | .prod a b => .mul (a.toQ p) (b.toQ p)
  | .scaled a c => .mul (a.toQ p) (.const c)

/-- **The lowering of a gate for the bytecode compiler** (Rust `quotient_expr_from_expression` with
    the closures of `DataQuotientExpressionEnv`, `vm/mod.rs:2338-2420`): `lowerN`, with the columns
    forgotten. Its tests and its errors are those of `lowerN`; its equations, case by case, are
    those of Rust's function (`lower_eqns`, `Midfall/Proofs/Quotient/Lower.lean`). -/
def lower {p : ℕ} (cs : ConstraintSystem (Fr p)) (L : QLayout) (e : Expression (Fr p)) :
    Except QError (QExpr (Fr p)) :=
  (lowerN cs L e).map (NExpr.toQ p)

/-! ### Seven-limb chains -/

/-- The names whose value is a known constant (Rust `const_vars`). -/
abbrev Known := List (String × Nat)

/-- The constants known after a line (Rust `record_yul_const_assignment`,
    `quotient.rs:1265-1274`). -/
def Known.add (K : Known) : QStep → Known
  | .const x c _ => (x, c) :: K
  | _ => K

/-- **The line is a product by the constant `c`**: its name and the other factor. The left factor is
    looked at first (Rust `parse_limb7_mul_assignment`, `quotient.rs:1240-1253`). -/
def mulBy (K : Known) (c : Nat) : QStep → Option (String × QArg)
  | .mul x (.nm a) b =>
      if K.lookup a = some c then some (x, .nm b)
      else if K.lookup b = some c then some (x, .nm a) else none
  | .mul x (.prod a b) d => if K.lookup d = some c then some (x, .prod a b) else none
  | _ => none

/-- What is left of a list of steps after some of them were looked at. -/
structure Seen where
  /-- The lines passed over, which stay. -/
  keep : List QStep
  /-- The constants known now. -/
  known : Known
  /-- The lines after. -/
  rest : List QStep

/-- **The next product by `c`**, among the first `n` lines (Rust, the inner loop of
    `try_limb7_chain`, `quotient.rs:1197-1217`, where `n` is 5). The lines before it are kept. -/
def nextMul (c : Nat) : (n : Nat) → Seen → Option (String × QArg × Seen)
  | 0, _ => none
  | n + 1, s => match s.rest with
    | [] => none
    | l :: ls => match mulBy s.known c l with
      | some (x, a) => some (x, a, { s with rest := ls })
      | none => nextMul c n ⟨s.keep ++ [l], s.known.add l, ls⟩

/-- The summand of `addmod(l, r, r)` that is not `m`, if `m` is one; the left one is looked at first
    (Rust `quotient.rs:1214-1220`). -/
def summand (m l r : String) : Option String :=
  if l = m then some r else if r = m then some l else none

/-- **The chain, from its running sum on**: for each coefficient a product by it and, on the line
    right after, the sum of the product and the running sum `acc`. The result is the last sum's name
    and the six factors (Rust `try_limb7_chain`, `quotient.rs:1195-1237`). `acc` is none before the
    first sum; then the other summand is the first operand of the call, and is returned too. -/
def chain : (cs : List Nat) → (acc : Option String) → Seen →
    Option (String × String × List QArg × Seen)
  | [], _, _ => none
  | c :: cs, acc, s => do
      let (m, a, s) ← nextMul c 5 s
      match s.rest with
      | .add x l r :: ls =>
          let other ← summand m l r
          guard (acc.all (· = other))
          let s := { s with rest := ls }
          if cs.isEmpty then return (x, other, [a], s)
          let (last, _, as, s) ← chain cs (some x) s
          return (last, other, a :: as, s)
      | _ => none

/-- **One chain at the start of the lines**, with the coefficients of `q_limb7` or of
    `q_limb7_wide`: the lines that stay, then the call. -/
def fuseChain (wide : Bool) (K : Known) (ls : List QStep) : Option Seen :=
  match chain (limb7Coeffs wide) none ⟨[], K, ls⟩ with
  | some (x, a0, [a1, a2, a3, a4, a5, a6], s) =>
      some { s with keep := s.keep ++ [.limb7 wide x a0 a1 a2 a3 a4 a5 a6] }
  | _ => none

/-- **Every seven-limb chain becomes one call** (Rust `specialize_limb7_chains`,
    `quotient.rs:1146-1178`), from the first line on, `q_limb7` before `q_limb7_wide`. `n` bounds
    the recursion; the number of lines is enough, since every round uses up at least one. -/
def fuseLimb7 : (n : Nat) → Known → List QStep → List QStep
  | 0, _, ls => ls
  | _, _, [] => []
  | n + 1, K, l :: ls =>
      match (fuseChain false K (l :: ls)).orElse fun _ => fuseChain true K (l :: ls) with
      | some s => s.keep ++ fuseLimb7 n s.known s.rest
      | none => l :: fuseLimb7 n (K.add l) ls

/-! ### Names that are read -/

/-- The names an operand reads. -/
def _root_.Midfall.Ir.Qvm.QArg.reads : QArg → List String
  | .nm x => [x]
  | .prod a b => [a, b]

/-- The names a step reads. -/
def _root_.Midfall.Ir.Qvm.QStep.reads : QStep → List String
  | .const .. | .load .. => []
  | .add _ a b => [a, b]
  | .mul _ a b => a.reads ++ [b]
  | .neg _ a | .pow5 _ a => [a]
  | .limb7 _ _ a0 a1 a2 a3 a4 a5 a6 => a0 :: [a1, a2, a3, a4, a5, a6].flatMap QArg.reads
  | .fold _ acc t e => acc.toList ++ [t, e]

/-- **The first name read that is not bound**, for steps after which the name `res` is read; `bound`
    are the names bound before. -/
def unbound (res : String) : (bound : List String) → List QStep → Option String
  | bound, [] => if res ∈ bound then none else some res
  | bound, s :: ss => match s.reads.find? (· ∉ bound) with
    | some x => some x
    | none => unbound res (s.dst :: bound) ss

/-! ### A gate's identity -/

/-- Where the value goes, for the builders: a bucket with the gap. -/
def Target.toQ (gap : Option Nat) : Target → QTarget
  | .main => .main
  | .sel s => .sel s (gap.getD 0)

/-- **A gate's identity**: the lines of its polynomial, computed as they stand in a scope of their
    own and without `q_pow5` (Rust `evaluate_and_reset`, `yul_emit.rs:867-870`, with
    `Evaluator::new`), chains of limbs fused. -/
def gateIdent (e : NExpr) (t : Target) (gap : Option Nat) : QIdent :=
  let v := (e.eval false).emit {}
  { steps := fuseLimb7 v.2.lines.length [] v.2.lines, res := v.1, target := t.toQ gap }

/-- The identity, or an error when one of its lines reads a name that is not bound. -/
def boundIdent (i : QIdent) : Except CError QIdent :=
  match unbound i.res [] i.steps with
  | none => .ok i
  | some x => .error (.unbound x)

end Midfall.Gen.Quotient
