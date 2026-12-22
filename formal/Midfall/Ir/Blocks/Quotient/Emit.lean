import Midfall.Ir.Blocks.Quotient.Modarith7
import Midfall.Ir.Blocks.Quotient.Steps

/-!
# Midfall.Ir.Blocks.Quotient.Emit: from an expression over evaluations to `let` lines

## Purpose
The native bodies of the quotient (permutation, lookup) are written by fixed emitters of the Rust
generator. They share three things, ported here: how a memory word holding an evaluation is
written, how one identity's value is folded into the main accumulator, and how an expression of the
constraint system becomes a sequence of `let` lines in which no value is computed twice. The
lookup body needs the last one: its inputs, tables and selectors are arbitrary expressions of
the circuit. Layer 2 (`Ir`) of SPEC §5.3.

The gates, the trash constraints and the lookups use the same emitter, and its lines are the steps
of `Steps.lean`, so what is proved about steps (`semL_steps`) holds for all of them. The emitter has
two halves: first the value, a tree with one node per line, without names; then the names, one
pass over the tree. A proof about the value of an expression needs the first half only.

## Main definitions
* `EvalWord`: a memory word holding an evaluation, by address or by the name of a constant.
* `NativePlan`: the addresses every native body uses. `NativePlan.named`: a load of one of them.
* `foldPC`: one step of the main accumulator, `A := A·y + v`.
* `NExpr`: expressions over evaluations. `NExpr.terms`: an expression as a sum of scaled terms.
* `VExpr`: a value to compute, one node per line. `NExpr.visit`, `NExpr.basic`,
  `NExpr.scaledTerm`, `sumV`, `NExpr.eval`: from the expression to it.
* `Names`, `Names.fresh`, `Names.bind`: the lines so far; a line with a new variable; the variable
  of a value, which gets a line only if it has none. `VExpr.emit`: **the emitter**.
* `compress`: the fold of a list of expressions by powers of a challenge.

## Emitted Yul
For the list `[a_1, (1 - f_24) · a_0]` compressed by `q_lookup_theta`:

    let a_1 := mload(0x8560)
    let var0 := addmod(mulmod(0, q_lookup_theta, r), a_1, r)
    let var1 := 0x1
    let f_24 := mload(0x8c20)
    let var2 := addmod(0, sub(r, f_24), r)
    let var3 := addmod(var1, var2, r)
    let a_0 := mload(0x8540)
    let var4 := mulmod(var3, a_0, r)
    let var5 := addmod(mulmod(var0, q_lookup_theta, r), var4, r)

The final variable is `var5`. The number of the next variable and the lines so far are the emitter's
state (`Names`); a second use of `1 - f_24` would emit nothing and return `var3`.

## Main statements
None (definitions only). The tests compare the output with the deployed text.

## Proof strategy
Not applicable.

## Assumptions
Constants of an expression are given as numbers below the scalar field's modulus `frMod`; the
arithmetic on coefficients (`NExpr.terms`) is modulo `frMod`.

## Not covered
* **Trace renders** (`push_quotient_trace`, `lowering/quotient.rs:989-1008`): the production render
  prints nothing there.
* **`compress_expressions_with_theta`** (`yul_emit.rs:722-737`), which loads θ itself: only the
  direct mode without an interpreter uses it.
* **An address `add(NAME, k)`**: `Value` can print it (`encoding/mod.rs:641-645`); the quotient
  reads one word by name, `INSTANCE_EVAL_MPTR`, and all others by number.
* **Evaluations in calldata** (`Word`'s first case, `encoding/mod.rs:770`): the main verifier copies
  every evaluation to memory.

## References
Rust, under `proofs/solidity-verifier/`: `src/lowering/quotient_numerator/yul_emit.rs` lines 98–118,
740–805, 808–825, 872–1093, 1097–1163; `src/lowering/quotient.rs` lines 1011–1048, 1277–1286;
`src/lowering/encoding/mod.rs` lines 625–649, 763–774. Template `QuotientHelpers.yul` lines 1–24.
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm

/-! ### Words and folds -/

/-- **A memory word that holds an evaluation**, as Rust's `Word` prints it
    (`encoding/mod.rs:634-649`, `763-774`). -/
inductive EvalWord
  /-- The word at a known address: `mload(0x8a40)`. -/
  | at (a : Nat)
  /-- The word at the Solidity constant `s`, whose value is `a`: `mload(INSTANCE_EVAL_MPTR)`. -/
  | sym (s : String) (a : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The byte address of the word. -/
def EvalWord.addr : EvalWord → Nat
  | .at a | .sym _ a => a

/-- How the address is printed (`encoding/mod.rs:634-649`): with an even number of digits, or as the
    name. -/
def EvalWord.fmt : EvalWord → NumFmt
  | .at _ => .hexEven
  | .sym s _ => .name s

/-- The load of the word. `d` is `CHALLENGE_MPTR`, where the region `data` starts. -/
def EvalWord.loadPE (d : Nat) (w : EvalWord) : PExpr :=
  .load (.lit w.addr w.fmt) "data" (dataIx d w.addr)

/-- **What every native body needs to know of the memory map**: the map of the main block, and the
    addresses of seven words that Solidity constants name (Rust `VerifierMemoryLayout`,
    `src/lowering/layout/memory.rs:439-460`). A native body puts its tables at the interpreter's
    stack, `MainMap.stack` (Rust `scratch_mptr`, `quotient.rs:1363`, `1547`). -/
structure NativePlan extends MainMap where
  /-- `THETA_MPTR`: the challenge θ. -/
  theta : Nat
  /-- `BETA_MPTR`: the challenge β. -/
  beta : Nat
  /-- `GAMMA_MPTR`: the challenge γ. -/
  gamma : Nat
  /-- `X_MPTR`: the evaluation point x. -/
  x : Nat
  /-- `L_0_MPTR`: the first Lagrange polynomial at x. -/
  l0 : Nat
  /-- `L_LAST_MPTR`: the last usable row's Lagrange polynomial at x. -/
  lLast : Nat
  /-- `L_BLIND_MPTR`: the sum of the blinding rows' Lagrange polynomials at x. -/
  lBlind : Nat
  /-- Rust `use_pow5_helper` (`yul_emit.rs:53`): print a fifth power as a call of `q_pow5`. -/
  pow5 : Bool
  /-- How the identities are added up. -/
  fold : Folding := .horner
  deriving Repr

/-- `mload(NAME)`, for a constant `NAME` of value `a` in the region `data`. -/
def NativePlan.named (P : NativePlan) (s : String) (a : Nat) : PExpr :=
  .load (pn s a) "data" (dataIx P.dataBase a)

/-- **One identity into the main accumulator** `A`, for the value of the variable `v`: `A := A · y`,
    then `A := A + v`, both modulo `r` (`push_structured_main_fold`, `quotient.rs:1277-1286`); or
    with the power of `y` from the table (`familyFoldPC`). `s` is the number of the identity. -/
def foldPC (P : NativePlan) (s : FoldSite) (v : String) : List PCode :=
  familyFoldPC P.toMainMap P.fold s v

/-- The lines of an emitter as code. -/
def NativePlan.steps (P : NativePlan) (l : List QStep) : List PCode :=
  l.map (QStep.toPCode P.dataBase (P.fold.pow5PF P.toMainMap))

/-! ### Expressions -/

/-- The kind of a column query, for the name of its variable. -/
inductive ColKind
  | advice | fixed | instance | challenge
  deriving DecidableEq, Repr

/-- **An expression of the constraint system**, each query with the word that holds its value: what
    the Rust emitter sees of midfall's `Expression<Fq>` through `meta` and `data`. Constants are
    numbers below `frMod`. -/
inductive NExpr
  /-- A constant. -/
  | const (c : Nat)
  /-- A query of the fixed column `i`, which holds a simple selector: its value is 1
      (`yul_emit.rs:1030-1033`). -/
  | selector (i : Nat)
  /-- A query of column `i` at rotation `rot` (for a challenge, `i` is its index and `rot` is not
      used), whose value is in the word `w`. -/
  | col (k : ColKind) (i : Nat) (rot : Int) (w : EvalWord)
  /-- `-a`. -/
  | neg (a : NExpr)
  /-- `a + b`. -/
  | sum (a b : NExpr)
  /-- `a · b`. -/
  | prod (a b : NExpr)
  /-- `a · c` for a constant `c`. -/
  | scaled (a : NExpr) (c : Nat)
  deriving DecidableEq, Repr

/-- The variable a query's value is bound to: `a_3`, `f_1_prev_1`, `a_0_next_1`, `i_2`, `c_0`
    (`qCol`: `column_eval_var`, `yul_emit.rs:1142-1148`; challenges 1061–1066). -/
def colVar (k : ColKind) (i : Nat) (rot : Int) : String :=
  match k with
  | .challenge => qCol "c" i 0
  | .advice => qCol "a" i rot
  | .fixed => qCol "f" i rot
  | .instance => qCol "i" i rot

/-- **An expression, times `k`, as a constant and a list of scaled terms**: sums, negations and
    scalings are opened, products and queries are terms (`collect_sum_terms`,
    `yul_emit.rs:932-954`). -/
def NExpr.terms : NExpr → Nat → Nat × List (Nat × NExpr)
  | .const c, k => (k * c % frMod, [])
  | .neg a, k => a.terms ((frMod - k) % frMod)
  | .sum a b, k =>
      let s := a.terms k
      let t := b.terms k
      ((s.1 + t.1) % frMod, s.2 ++ t.2)
  | .scaled a c, k => a.terms (k * c % frMod)
  | e, k => (0, [(k, e)])

/-- The leaves of a product tree, left to right (`collect_product_factors`,
    `yul_emit.rs:1151-1163`). -/
def NExpr.factors : NExpr → List NExpr
  | .prod a b => a.factors ++ b.factors
  | e => [e]

/-- The base of a fifth power, if the expression is a product of five equal factors
    (`pow5_base_expr`, `yul_emit.rs:808-825`, once the helper is enabled). -/
def NExpr.pow5Base (e : NExpr) : Option NExpr :=
  match e.factors with
  | b :: bs => if bs.length = 4 ∧ bs.all (· == b) then some b else none
  | [] => none

/-- The address of a query's word when it is printed as a number (`expression_memory_ptr`,
    `yul_emit.rs:769-805`); simple selectors, challenges, words with a name and compound expressions
    have none. -/
def NExpr.addr? : NExpr → Option Nat
  | .col .challenge _ _ _ => none
  | .col _ _ _ (.at a) => some a
  | _ => none

/-! ### The value to compute -/

/-- **A value as the emitter computes it**: one node per printed line, before the lines have names.
    `NExpr.eval` turns an expression into such a tree (what is computed), `VExpr.emit` turns the
    tree into lines (how the values are called). -/
inductive VExpr
  /-- A number: `0x…`. -/
  | lit (c : Nat)
  /-- The word `w`, whose variable is called `x`. -/
  | word (x : String) (w : EvalWord)
  /-- `addmod(0, sub(r, a), r)`. -/
  | neg (a : VExpr)
  /-- `addmod(a, b, r)`. -/
  | add (a b : VExpr)
  /-- `mulmod(a, b, r)`. -/
  | mul (a b : VExpr)
  /-- `mulmod(mulmod(a, b, r), c, r)`. -/
  | mul3 (a b c : VExpr)
  /-- `q_pow5(a)`. -/
  | pow5 (a : VExpr)
  deriving DecidableEq, Repr, Inhabited

/-- **An expression, node by node** (the visitor of `evaluate_basic`, `yul_emit.rs:1024-1092`). -/
def NExpr.visit : NExpr → VExpr
  | .const c => .lit c
  | .selector _ => .lit 1
  | .col k i rot w => .word (colVar k i rot) w
  | .neg a => .neg a.visit
  | .sum a b => .add a.visit b.visit
  | .prod a b => .mul a.visit b.visit
  | .scaled a c => .mul a.visit (.lit c)

/-- `pow5Base`, when the helper is enabled (`h`). -/
def NExpr.pow5? (h : Bool) (e : NExpr) : Option NExpr := if h then e.pow5Base else none

/-- **An expression, a fifth power at its root recognised** (`evaluate_basic`,
    `yul_emit.rs:1011-1093`). The base of a fifth power is no product, so it is visited directly. -/
def NExpr.basic (h : Bool) (e : NExpr) : VExpr :=
  match e.pow5? h with
  | some b => .pow5 b.visit
  | none => e.visit

/-- **A term times a known coefficient** (`evaluate_scaled_term`, `yul_emit.rs:957-1008`): a
    coefficient 1 is not printed; a product takes the coefficient into its own line. -/
def NExpr.scaledTerm (h : Bool) (e : NExpr) (c : Nat) : VExpr :=
  match e.pow5? h, e with
  | none, .prod a b =>
      if c = 1 then .mul (a.basic h) (b.basic h) else .mul3 (a.basic h) (b.basic h) (.lit c)
  | _, e => if c = 1 then e.basic h else .mul (e.basic h) (.lit c)

/-- **The sum of a constant and scaled terms**, from left to right; a constant 0 is not printed
    before a term (`yul_emit.rs:900-929`). -/
def sumV (h : Bool) (c : Nat) : List (Nat × NExpr) → VExpr
  | [] => .lit c
  | t :: ts =>
      let first := t.2.scaledTerm h t.1
      ts.foldl (fun acc t => .add acc (t.2.scaledTerm h t.1))
        (if c = 0 then first else .add (.lit c) first)

/-- **An expression, its sums flattened first** (`evaluate`, `yul_emit.rs:872-929`): a sum becomes
    its constant, if not 0, plus its terms from left to right. An expression that is one term with
    coefficient 1, or 0 without any term, is computed as it stands. `h`: the helper `q_pow5` may be
    used. -/
def NExpr.eval (h : Bool) (e : NExpr) : VExpr :=
  let s := e.terms 1
  let ts := s.2.filter (·.1 ≠ 0)
  if s.1 = 0 ∧ (ts = [] ∨ ts.map Prod.fst = [1]) then e.basic h else sumV h s.1 ts

/-! ### The names -/

/-- **The lines of one Yul scope so far** (Rust's `var_counter` and `var_cache`,
    `yul_emit.rs:1112-1129`, empty at the start of each scope: `reset_locals`). The lines are also
    the memory of the values that have a variable: Rust keys that memory by the printed text. -/
structure Names where
  /-- The number of the next `varN`. -/
  count : Nat := 0
  /-- The lines, first to last. -/
  lines : List QStep := []
  deriving Repr, Inhabited

/-- **A line with a new `varN`**, not remembered as a value (`fresh_var` and a line written by hand,
    `yul_emit.rs:751-755`). `f` is the line, given its variable. The result is the variable and the
    lines after it, as in the next two functions. -/
def Names.fresh (n : Names) (f : String → QStep) : String × Names :=
  (qVar n.count, { count := n.count + 1, lines := n.lines ++ [f (qVar n.count)] })

/-- **The variable of a value**: that of an earlier line with the same right-hand side, else a new
    line, called `x` if a name is given and `varN` if not (`init_var`, `yul_emit.rs:1112-1122`). -/
def Names.bind (n : Names) (f : String → QStep) (x : Option String := none) : String × Names :=
  match n.lines.find? fun s => s = f s.dst with
  | some s => (s.dst, n)
  | none => match x with
      | some x => (x, { n with lines := n.lines ++ [f x] })
      | none => n.fresh f

/-- **The lines of a value**, operands first, each value once. -/
def VExpr.emit : VExpr → Names → String × Names
  | .lit c, n => n.bind (.const · c)
  | .word x w, n => n.bind (.load · w.addr w.fmt) (some x)
  | .neg a, n =>
      let a := a.emit n
      a.2.bind (.neg · a.1)
  | .add a b, n =>
      let a := a.emit n
      let b := b.emit a.2
      b.2.bind (.add · a.1 b.1)
  | .mul a b, n =>
      let a := a.emit n
      let b := b.emit a.2
      b.2.bind (.mul · (.nm a.1) b.1)
  | .mul3 a b c, n =>
      let a := a.emit n
      let b := b.emit a.2
      let c := c.emit b.2
      c.2.bind (.mul · (.prod a.1 b.1) c.1)
  | .pow5 a, n =>
      let a := a.emit n
      a.2.bind (.pow5 · a.1)

/-- **The value of a list of expressions compressed by a challenge**: `acc := acc · ch + e` for each
    `e`, from 0 (`compress_expressions`, `yul_emit.rs:740-763`). `ch` is a variable. The
    accumulators are new variables and are not remembered. `acc` is the accumulator so far. -/
def compress (h : Bool) (ch : String) : List NExpr → (acc : Option String := none) → Names →
    String × Names
  | [], some v, n => (v, n)
  | [], none, n => n.fresh (.const · 0 .dec)
  | e :: es, acc, n =>
      let v := (e.eval h).emit n
      let u := v.2.fresh (.fold · acc ch v.1)
      compress h ch es (some u.1) u.2

end Midfall.Ir.Qvm
