import Midfall.Ir.Blocks.Quotient.Arms
import Midfall.Ir.Blocks.Regions
import Midfall.Ir.Names
import Midfall.Ir.Sem

/-!
# Midfall.Ir.Blocks.Quotient.Steps: straight-line identities, as lists of steps

## Purpose
The generator turns some gate expressions into Yul without a loop: the first gates of the circuit
(computed inline before the interpreter), the bodies of the `native_identity` arm, and the trash
constraints after the interpreter. Such a text is a list of `let name := …` lines, each of one of
a few shapes. This file gives the shapes as a datatype (`QStep`), the code of a list of steps, the
value each name gets (`stepsDen`), and the code around the steps: the store of the result, the two
fold snippets, the trash block. Layer 2 (`Ir`) of SPEC §5.3.

The steps are data: this file does not say which steps a gate expression gives. The compiler from
expressions to steps is `Midfall/Ir/Blocks/Quotient/Emit.lean` with
`Midfall/Gen/Plan/Quotient/Gate.lean`; its theorem, `gateIdent_sem`
(`Midfall/Proofs/Quotient/Lines.lean`), uses `stepsDen` and `sem_identEval`.

## Main definitions
* `qVar`, `qCol`: the names the emitter gives (`var12`, `a_3_next_1`).
* `QArg`, `QStep`: an operand, a step. `QStep.dst`: the name it binds. `QStep.helper`: the helper
  it calls.
* `qPow5PF`, `qLimb7PF`, `limb7Coeffs`: the helpers `q_pow5`, `q_limb7` and `q_limb7_wide`.
* `QStep.toPCode`: the step's code.
* `wordR`, `addR`, `mulR`, `negR`, `QArg.den`, `QStep.den`, `stepsDen`: **the denotation**, on
  words.
* `advancePC`, `mainFoldPC`, `selFoldPC`: the fold snippets.
* `QTarget`, `QIdent`, `identEvalPC`, `identPC`: one identity: its block and its fold.
* `inlineTrivia`, `inlinePC`: the inline identities. `QTrash`, `trashTermPC`, `trashPC`: the
  trash block.
* `valOf`, `dataMem`, `StepsOk`: a name's value, the memory the denotation reads, what the
  statements ask of a list of steps.

## What is printed
An identity whose value goes to the selector bucket 2 with a power gap of 1 prints (the addresses
are made up; every line has the same indentation, the lines inside the braces too):

```
{
let var0 := 0x1                                   const
let a_1 := mload(0x2540)                          load
let f_5 := mload(0x2a80)                          load
let var1 := addmod(a_1, f_5, r)                   add
let a_1_next_1 := mload(0x25e0)                   load
let var2 := addmod(0, sub(r, a_1_next_1), r)      neg
let var3 := addmod(var1, var2, r)                 add
let var4 := mulmod(var0, var3, r)                 mul
mstore(0x4980, var4)
}
mstore(0x4320, mulmod(mload(0x4320), y, r))
{
let q_selector_ptr := add(SELECTOR_ACC_MPTR, 0x40)
let q_selector_acc := mload(q_selector_ptr)
q_selector_acc := mulmod(q_selector_acc, mload(add(0x4360, 0x20)), r)
mstore(q_selector_ptr, addmod(q_selector_acc, mload(0x4980), r))
}
```

| Slot | Use | Meaning |
| --- | --- | --- |
| `data[dataIx p]` | read by `load`, by the trash block | an evaluation, a challenge |
| `stack[0]` | written, then read by the fold | the identity's value |
| `numer[0]` | read and written | the main accumulator `A`: `A := A · y`, or `A := A · y + v` |
| `sel[i]` | read and written | bucket `B_i := B_i · y^gap + v` |
| `spow[gap]` | read when `gap ≠ 0` | `y^gap` |

## The forms of the Rust emitter
Lines of `yul_emit.rs`, unless the file is named:

| Rust | form | here |
| --- | --- | --- |
| `904`, `973`, `989`, `1003`, `1025`, `1085` (a constant) | `let v := 0x…` | `const` |
| `1033` (a simple selector, which has no evaluation) | `let v := 0x1` | `const` |
| `727`, `927` (an empty sum) | `let v := 0x0` | `const` |
| `759` (an empty list of constraints) | `let v := 0` | `const … .dec` |
| `1041`, `1053`, `1059`, `1062` (a column, a challenge) | `let v := mload(p)` | `load` |
| `917`, `1073` | `addmod(a, b, r)` | `add` |
| `1068` | `addmod(0, sub(r, a), r)` | `neg` |
| `976`, `986`, `1005`, `1079`, `1088` | `mulmod(a, b, r)` | `mul` |
| `991` (a product with a coefficient) | `mulmod(mulmod(a, b, r), c, r)` | `mul`, `QArg.prod` |
| `966`, `1014` | `q_pow5(a)` | `pow5` |
| `quotient.rs:1233` | `q_limb7(…)`, `q_limb7_wide(…)` | `limb7` |
| `753` (trash and lookup) | `addmod(mulmod(acc, t, r), e, r)` | `fold` |

## Main statements
* `call_sem`, `qPow5_sem`, `qLimb7_sem`: what a call of a helper computes.
* `sem_step`, `semL_steps_then`, `semL_steps`: running the steps binds each name to its denotation
  and changes nothing else.
* `sem_identEval`: running an identity's block writes the denotation of its result into the
  scratch word and changes nothing else.

## Proof strategy
Induction on the list of steps, with one case per step. A `let` is one unfolding of the meaning; a
helper call runs the helper's body, which has a fixed number of statements.

## Assumptions
None. The two statements ask that `r` is bound to the field's order, that no step binds `r`, and
that the helper table has the helpers the steps call. They do not ask that the names read are
bound: an unbound name reads 0 in both the code and the denotation, and the check refuses it.

## Not covered
* `calldataload(p)` in place of `mload(p)`: `Word` can print it (`encoding/mod.rs:770`), but every
  evaluation is in memory (`encoding/mod.rs:334-358`).
* An address `add(NAME, k)`: `Value` can print it (`encoding/mod.rs:641-645`); the only named
  address the emitter reads is `INSTANCE_EVAL_MPTR`, with no offset.
* The trace lines (`quotient.rs:989-1009`, a debugging option of the generator): `trace_u256`
  makes a log, which the code type does not have.
* A fold over several positions (`quotient.rs:1044-1049`, a loop): every caller passes 1.
* The lines of `permutation_computations`, `lookup_computations` and `trashcan_computations`
  (`yul_emit.rs:251-710`): the generator parses them back and never prints them.
* `inlinePC` with no identity (a circuit without gates before the interpreter): its comment lines
  need a statement after them. The caller must put `inlineTrivia` before what comes next.

## References
Rust `proofs/solidity-verifier/src/lowering/quotient_numerator/yul_emit.rs:818-1160`,
`src/lowering/quotient.rs:932-1054`, `1146-1238`, `1277-1286`, `1762-1806`,
`src/lowering/quotient_numerator/vm/mod.rs:517-533`; templates
`partials/quotient_numerator/QuotientNumeratorBlock.yul:139-147`, `1117-1124`, `1201-1205` and
`QuotientHelpers.yul:7-69`; deployed contract lines 1320–1335, 1462–1564, 2169–2442, 2495–2687.
SPEC §7.3, §9 ("Text"); ADR 0008.
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm
open YulSemantics.EVM (U256 ExecEnv)

/-! ### Names -/

/-- The emitter's `n`-th temporary, `var12` (`next_var`, `yul_emit.rs:1125`). -/
def qVar (n : Nat) : String := idxName "var" n

/-- The name of a column's evaluation: the kind `p` (`f`, `a`, `i`), the column, the rotation
    (`column_eval_var`, `yul_emit.rs:1142`): `a_3`, `a_3_next_1`, `a_3_prev_1`. -/
def qCol (p : String) (c : Nat) (rot : Int) : String :=
  let base := p ++ "_" ++ toString c
  if rot = 0 then base
  else if rot < 0 then base ++ "_prev_" ++ toString rot.natAbs
  else base ++ "_next_" ++ toString rot.natAbs

/-! ### The steps -/

/-- An operand: a name, or a product of two names written in place. The emitter names every value
    before it uses it, except the product of a scaled product (`yul_emit.rs:995`); the seven-limb
    fusion moves such a product into the call. -/
inductive QArg
  /-- The name `x`. -/
  | nm (x : String)
  /-- `mulmod(a, b, r)`. -/
  | prod (a b : String)
  deriving DecidableEq, Repr, Inhabited

/-- **A step**: one line `let x := …` of a generated identity. The module docstring lists the Rust
    lines of each form. -/
inductive QStep
  /-- `let x := c`, `c` written as `f` says. The emitter writes the shortest hexadecimal form, but
      a decimal `0` for the value of an empty list of trash constraints. -/
  | const (x : String) (c : Nat) (f : NumFmt := .hexMin)
  /-- `let x := mload(p)`: a word of the region `data`, its address `p` written as `f` says: a
      number, or the constant `INSTANCE_EVAL_MPTR`. -/
  | load (x : String) (p : Nat) (f : NumFmt := .hexEven)
  /-- `let x := addmod(a, b, r)`. -/
  | add (x a b : String)
  /-- `let x := mulmod(a, b, r)`; with a product `a`, a product times its coefficient `b`. -/
  | mul (x : String) (a : QArg) (b : String)
  /-- `let x := addmod(0, sub(r, a), r)`. -/
  | neg (x a : String)
  /-- `let x := q_pow5(a)`. -/
  | pow5 (x a : String)
  /-- `let x := q_limb7(a0, …, a6)`, or `q_limb7_wide` when `wide`: a chain of six products and six
      sums with fixed coefficients, in one call. -/
  | limb7 (wide : Bool) (x a0 : String) (a1 a2 a3 a4 a5 a6 : QArg)
  /-- `let x := addmod(mulmod(acc, t, r), e, r)`: one step of the batching of a list of
      expressions by the challenge in `t`; the first has no accumulator and writes `0`. -/
  | fold (x : String) (acc : Option String) (t e : String)
  deriving DecidableEq, Repr, Inhabited

/-- The name a step binds. -/
def QStep.dst : QStep → String
  | .const x .. | .load x .. | .add x .. | .mul x .. | .neg x .. | .pow5 x .. | .limb7 _ x ..
  | .fold x .. => x

/-! ### The helpers -/

/-- `addmod(a, b, n)`, a shorthand for this file. -/
abbrev paddmod (a b n : PExpr) : PExpr := .op3 .addmod a b n

/-- **`q_pow5(x)`**, the fifth power (`QuotientHelpers.yul:7-22`), with its own comment. The
    comment before it on all optional helpers (`:1-5`) is printed in every contract and is not part
    of this definition. The comment says that the generator uses the helper for gates; it does so
    only for trash constraints and lookups (`quotient.rs:1823`). -/
def qPow5PF : PFn where
  pre := [c' "VK-specialized identity helper for Poseidon S-box terms.",
    c' "",
    c' "Rust source shape:",
    c' "  circuits/src/hash/poseidon/poseidon_chip.rs::sbox",
    c' "  full_round_gate / partial_round_gate",
    c' "  circuits/src/hash/poseidon/round_skips.rs::RoundId",
    c' "",
    c' "The Rust verifier only sees this as an Expression tree from",
    c' "`vk.cs.gates`; the generator emits q_pow5 after recognizing five",
    c' "equal multiplicative factors. It is a codegen shortcut for x^5,",
    c' "not a separate verifier rule."]
  name := "q_pow5"
  params := ["x"]
  rets := ["z"]
  body := [.letE "q_r" (pn "FR_MODULUS" frMod),
    .letE "x2" (pmulmod (pv "x") (pv "x") (pv "q_r")),
    .assign "z" (pmulmod (pv "x") (pmulmod (pv "x2") (pv "x2") (pv "q_r")) (pv "q_r"))]

/-- **`q_pow5(x)` in the direct quotient**: the same, with the modulus from the word at `a`, where
    the direct quotient's section puts it (Rust `quotient_block`,
    `quotient_numerator/direct/emit.rs:846-853`, on the branch `quotient-hybrid`). The word is
    number 1 of the region `msm`. -/
def qPow5DirectPF (a : Nat) : PFn where
  pre := [c' "x^5 (Poseidon S-box) used by the structured family bodies."]
  name := "q_pow5"
  params := ["x"]
  rets := ["z"]
  body := [.letE "q_r" (.load (pn "Q_R_MPTR" a) "msm" 1),
    .letE "x2" (pmulmod (pv "x") (pv "x") (pv "q_r")),
    .assign "z" (pmulmod (pv "x") (pmulmod (pv "x2") (pv "x2") (pv "q_r")) (pv "q_r"))]

/-- **The six coefficients** of `q_limb7` (`LIMB7_YUL_COEFFS`, `vm/mod.rs:517`) and of
    `q_limb7_wide` (`WIDE_LIMB7_YUL_COEFFS`, `:526`): powers of the limb base of the foreign field,
    modulo `r`. They are constants of the generator, not of a circuit. -/
def limb7Coeffs (wide : Bool) : List Nat :=
  if wide then
    [0x100000000000000, 0x10000000000000000000000000000,
     0x1000000000000000000000000000000000000000000,
     0x100000000000000000000000000000000000000000000000000000000,
     0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c,
     0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b]
  else
    [0x100000000000000, 0x10000000000000000000000000000, 0x400000000,
     0x40000000000000000000000, 0x1000, 0x100000000000000000]

/-- **`q_limb7(x0, …, x6)`**, or `q_limb7_wide` when `wide` (`QuotientHelpers.yul:26-46`,
    `50-69`): `x0 + c1·x1 + … + c6·x6` with the coefficients `limb7Coeffs wide`. The deployed
    contract has neither. -/
def qLimb7PF (wide : Bool) : PFn where
  pre := if wide then
      [c' "Wide helper for the pairwise-product side of foreign-field",
       c' "multiplication.",
       c' "",
       c' "Rust source shape:",
       c' "  foreign/gates/mul.rs::Foreign-field multiplication",
       c' "  xys = pair_wise_prod(xs, ys)",
       c' "  sum_exprs(double_base_powers, xys)",
       c' "",
       c' "Native multiplication callbacks group repeated 7-term slices of",
       c' "the double-base product-convolution basis into q_limb7_wide."]
    else
      [c' "Compact evaluator for a recurring 7-limb foreign-field linear",
       c' "combination.",
       c' "",
       c' "Rust source shape:",
       c' "  circuits/src/field/foreign/params.rs::base_powers",
       c' "  foreign/gates/norm.rs::Foreign-field normalization",
       c' "  foreign/gates/mul.rs::Foreign-field multiplication",
       c' "",
       c' "This evaluates sum_i base_powers[i] * limb_i over Fr for this",
       c' "generated 7-limb basis. It is used for normalization and the",
       c' "sum_x/sum_y/sum_z pieces of multiplication."]
  name := if wide then "q_limb7_wide" else "q_limb7"
  params := ["x0", "x1", "x2", "x3", "x4", "x5", "x6"]
  rets := ["z"]
  body := .letE "q_r" (pn "FR_MODULUS" frMod) ::
    ([("x0", "x1"), ("z", "x2"), ("z", "x3"), ("z", "x4"), ("z", "x5"), ("z", "x6")].zip
      (limb7Coeffs wide)).map fun t =>
        .assign "z" (paddmod (pv t.1.1) (pmulmod (pm t.2) (pv t.1.2) (pv "q_r")) (pv "q_r"))

/-- The helper a step calls. The contract contains a helper exactly when a printed line calls it
    (`helper_flags`, `quotient.rs:93`). -/
def QStep.helper : QStep → Option PFn
  | .pow5 .. => some qPow5PF
  | .limb7 w .. => some (qLimb7PF w)
  | _ => none

/-! ### The code of the steps -/

/-- An operand's expression. -/
def QArg.px : QArg → PExpr
  | .nm x => pv x
  | .prod a b => pmulmod (pv a) (pv b) (pv "r")

/-- **The code of a step**; `D` is the address of the region `data` (`CHALLENGE_MPTR`). A load is
    annotated with the word its address is; a call carries the helper's own body, which is the same
    at every call. `h` is the definition of `q_pow5`. -/
def QStep.toPCode (D : Nat) (h : PFn := qPow5PF) : QStep → PCode
  | .const x c f => .letE x (.lit c f)
  | .load x p f => .letE x (.load (.lit p f) "data" (dataIx D p))
  | .add x a b => .letE x (paddmod (pv a) (pv b) (pv "r"))
  | .mul x a b => .letE x (pmulmod a.px (pv b) (pv "r"))
  | .neg x a => .letE x (paddmod (pd 0) (.op2 .sub (pv "r") (pv a)) (pv "r"))
  | .pow5 x a => .call true [x] h.name [pv a] (toACodeL h.body)
  | .limb7 w x a0 a1 a2 a3 a4 a5 a6 =>
      .call true [x] (qLimb7PF w).name [pv a0, a1.px, a2.px, a3.px, a4.px, a5.px, a6.px]
        (toACodeL (qLimb7PF w).body)
  | .fold x acc t e =>
      .letE x (paddmod (pmulmod (match acc with | some a => pv a | none => pd 0) (pv t) (pv "r"))
        (pv e) (pv "r"))

/-! ### The denotation -/

/-- The field's order as a word: the value of the variable `r`. -/
abbrev wordR : U256 := BitVec.ofNat 256 frMod

/-- `addmod(a, b, r)` on words: as numbers, `(a + b) mod r`
    (`Midfall.Proofs.Algebra.addmod_r`). -/
def addR (a b : U256) : U256 := Op3.eval .addmod a b wordR

/-- `mulmod(a, b, r)` on words: as numbers, `(a · b) mod r`
    (`Midfall.Proofs.Algebra.mulmod_r`). -/
def mulR (a b : U256) : U256 := Op3.eval .mulmod a b wordR

/-- `addmod(0, sub(r, a), r)` on words. For `a ≤ r` it is `(r - a) mod r`, the negation; for a
    larger `a` the subtraction wraps around `2^256`. -/
def negR (a : U256) : U256 := addR 0 (Op2.eval .sub wordR a)

/-- The value of an operand, when the names have the values `E`. -/
def QArg.den (E : String → U256) : QArg → U256
  | .nm x => E x
  | .prod a b => mulR (E a) (E b)

/-- **The value a step gives its name**, when memory holds the word `m p` at address `p` and the
    names bound so far have the values `E`. -/
def QStep.den (m : Nat → U256) (E : String → U256) : QStep → U256
  | .const _ c _ => BitVec.ofNat 256 c
  | .load _ p _ => m p
  | .add _ a b => addR (E a) (E b)
  | .mul _ a b => mulR (a.den E) (E b)
  | .neg _ a => negR (E a)
  | .pow5 _ a => mulR (E a) (mulR (mulR (E a) (E a)) (mulR (E a) (E a)))
  | .limb7 w _ a0 a1 a2 a3 a4 a5 a6 =>
      ((limb7Coeffs w).zip [a1, a2, a3, a4, a5, a6]).foldl
        (fun z t => addR z (mulR (BitVec.ofNat 256 t.1) (t.2.den E))) (E a0)
  | .fold _ acc t e =>
      addR (mulR (match acc with | some a => E a | none => 0) (E t)) (E e)

/-- **The denotation of a list of steps**: the value each name has after them. `m p` is the word at
    address `p` (the evaluations and challenges the steps load), `E` the values of the names before
    (0 for a name that is not bound). The values are words, not field elements: a load gives what
    memory holds, a literal gives itself, and only the arithmetic steps reduce modulo `r`.
    `semL_steps` says that the code computes this; the compiler from gate expressions will be proved
    against it. -/
def stepsDen (m : Nat → U256) : List QStep → (String → U256) → String → U256
  | [], E => E
  | s :: ss, E => stepsDen m ss fun x => if s.dst = x then s.den m E else E x

/-! ### The folds -/

section Folds
variable (m : MainMap)

/-- The identity's value, read back from the scratch word (`eval_scratch_slot`, which is the base
    of the interpreter's stack, `quotient.rs:1822`). -/
def scratchPX : PExpr := .load (pm m.stack) "stack" 0

/-- **One position of the `y` batch** (`push_structured_fold_advance` with count 1,
    `quotient.rs:1027`): the main accumulator is multiplied by `y`. Every identity does this, those
    of a selector too. -/
def advancePC : PCode :=
  .store (pm m.numer) "numer" 0 (pmulmod (.load (pm m.numer) "numer" 0) (pv "y") (pv "r"))

/-- **The fold into the main accumulator** (`push_structured_main_fold`, `quotient.rs:1277`; the
    main case of `direct_quotient_block`, `:957`): `A := A · y`, then `A := A + v`. The native
    permutation and lookup bodies use the same two lines. -/
def mainFoldPC (v : PExpr) : List PCode :=
  [advancePC m,
   .store (pm m.numer) "numer" 0 (paddmod (.load (pm m.numer) "numer" 0) v (pv "r"))]

/-- **The fold into selector bucket `idx`** (the selector case of `direct_quotient_block`,
    `quotient.rs:964-983`): the main accumulator moves one position, the bucket is multiplied by
    `y^gap` (no line when `gap` is 0) and gains the identity's value. `gap` is the number of
    positions since the bucket's last identity. -/
def selFoldPC (idx gap : Nat) : List PCode :=
  [advancePC m,
   .block ([.letE "q_selector_ptr" (padd (pn "SELECTOR_ACC_MPTR" m.sel) (pm (32 * idx))),
      .letE "q_selector_acc" (.load (pv "q_selector_ptr") "sel" idx)] ++
    (if gap = 0 then [] else
      [.assign "q_selector_acc" (pmulmod (pv "q_selector_acc")
        (.load (padd (pm m.spow) (pm (32 * gap))) "spow" gap) (pv "r"))]) ++
    [.store (pv "q_selector_ptr") "sel" idx
      (paddmod (pv "q_selector_acc") (scratchPX m) (pv "r"))])]

/-! ### The two ways to fold

An identity's value `v` goes into the main accumulator `A` in one of two ways. The interpreter
computes `A := A · y + v` for one identity after the other. The direct quotient has a table of the
powers of `y` and computes `A := A + y^(m-1-j) · v` for identity `j` of `m`. The permutation
argument, the lookups and the trash arguments are printed by the same emitters for both. -/

/-- **How the identities are added up** (Rust `StructuredFold`, `lowering/quotient.rs`, on the
    branch `quotient-hybrid`). -/
inductive Folding
  /-- `A := A · y`, then `A := A + v`. -/
  | horner
  /-- `A := A + y^(m-1-j) · v`, for `m` identities. -/
  | weighted (m : Nat)
  deriving DecidableEq, Repr

/-- **The number of an identity where it is folded**: a number, or in a loop a number plus the
    loop's variable. -/
structure FoldSite where
  /-- The number of the identity, or the number for the value 0 of the loop's variable. -/
  base : Nat
  /-- The loop's variable, and its value in this iteration. -/
  loop : Option (String × Nat) := none

/-- The number of the identity. -/
def FoldSite.ix (s : FoldSite) : Nat := s.base + (s.loop.map (·.2)).getD 0

/-- **The power of `y` for an identity**, a word of the table: `mload(YP_7)`, or in a loop
    `mload(sub(YP_7, shl(5, q_perm_i)))`. -/
def weightPX (n : Nat) (s : FoldSite) : PExpr :=
  let k := n - 1 - s.base
  let a := pn (idxName "YP_" k) (m.spow + 32 * k)
  .load (match s.loop with | none => a | some i => .op2 .sub a (.op2 .shl (pd 5) (pv i.1)))
    "spow" (n - 1 - s.ix)

/-- **The fold of the identity number `s`**, whose value is in the variable `v`. -/
def familyFoldPC (F : Folding) (s : FoldSite) (v : String) : List PCode :=
  match F with
  | .horner => mainFoldPC m (pv v)
  | .weighted n =>
      let a := pn "Q_MAIN_ACC" m.numer
      [.store a "numer" 0 (paddmod (.load a "numer" 0) (pmulmod (weightPX m n s) (pv v) (pv "r"))
        (pv "r"))]

/-- The definition of `q_pow5` in the contract. -/
def Folding.pow5PF : Folding → PFn
  | .horner => qPow5PF
  | .weighted _ => qPow5DirectPF (m.numer + 32)

/-! ### One identity -/

/-- Where an identity's value goes (`QuotientTarget`, `vm/mod.rs`, with the gap of
    `selector_fold_plan`). -/
inductive QTarget
  /-- The main accumulator: the identity has no simple selector. -/
  | main
  /-- Selector bucket `idx`, `gap` positions after its previous identity. -/
  | sel (idx gap : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- **An identity computed by steps**: an inline identity or a native body. -/
structure QIdent where
  /-- The lines that compute it (`QuotientIdentity.lines`, after `specialize_limb7_chains`). -/
  steps : List QStep
  /-- The name that holds its value (`QuotientIdentity.var`). -/
  res : String
  /-- Where the value goes. -/
  target : QTarget
  deriving Repr, Inhabited

/-- **The evaluation of an identity** (`quotient.rs:941-948`): a block with the steps and the store
    of the result. The block ends the scope of the names, so every identity can use `var0`. -/
def identEvalPC (i : QIdent) : PCode :=
  .block (i.steps.map (QStep.toPCode m.dataBase) ++ [.store (pm m.stack) "stack" 0 (pv i.res)])

/-- **An identity and its fold** (`direct_quotient_block`, `quotient.rs:932`, without the trace
    lines). For the native identity number `k` this is the body `nb (.ident k)` of
    `nativeIdentPC`. -/
def identPC (i : QIdent) : List PCode :=
  identEvalPC m i :: match i.target with
    | .main => mainFoldPC m (scratchPX m)
    | .sel idx gap => selFoldPC m idx gap

/-- The blank line and the comment before the inline identities (template lines 139–142). -/
def inlineTrivia : List Trivia :=
  [.blank,
   c' "Direct inline prefix. These identities are generated as Yul",
   c' "before entering the VM. They use the same fold snippets as",
   c' "VM/native identities, so they occupy the same y-batch order."]

/-- **The inline identities** (template lines 139–147), at most four
    (`DEFAULT_HYBRID_QUOTIENT_INLINE_IDENTITIES`, `config.rs:12`). Precondition: at least one (see
    "Not covered"). -/
def inlinePC (is : List QIdent) : List PCode := prePC inlineTrivia (is.flatMap (identPC m))

/-! ### The trash block -/

/-- **One trash argument.** -/
structure QTrash where
  /-- The steps of the constraints, with one `fold` by `q_trash_tau` after each, then those of the
      selector. -/
  steps : List QStep
  /-- The name that holds the batched constraints. -/
  comp : String
  /-- The name that holds the selector's value. -/
  sel : String
  /-- The address of the trash polynomial's evaluation (`trashcan_evals[idx]`). -/
  evalP : Nat
  /-- The number of its identity among all (for `Folding.weighted`). -/
  first : Nat := 0
  deriving Repr, Inhabited

/-- **The block of one trash argument** (`quotient.rs:1778-1801`): the steps, then
    `comp - (1 - sel) · eval`, folded into the main accumulator. -/
def trashTermPC (F : Folding) (t : QTrash) : PCode :=
  .block (t.steps.map (QStep.toPCode m.dataBase (F.pow5PF m)) ++
    [.letE "q_trash_one_minus_selector"
       (paddmod (pd 1) (.op2 .sub (pv "r") (pv t.sel)) (pv "r")),
     .letE "q_trash_scaled" (pmulmod (pv "q_trash_one_minus_selector")
       (.load (ph t.evalP) "data" (dataIx m.dataBase t.evalP)) (pv "r")),
     .letE "q_trash_eval" (paddmod (pv t.comp) (.op2 .sub (pv "r") (pv "q_trash_scaled"))
       (pv "r"))] ++
    familyFoldPC m F ⟨t.first, none⟩ "q_trash_eval")

/-- **The trash block** (`structured_trash_loop_block`, `quotient.rs:1762`): the trash challenge,
    whose address is `tau` (`TRASH_CHALLENGE_MPTR`), then one block per argument. Printed only when
    the circuit has a trash argument. -/
def trashPC (F : Folding) (tau : Nat) (ts : List QTrash) : PCode :=
  .block (.letE "q_trash_tau"
      (.load (pn "TRASH_CHALLENGE_MPTR" tau) "data" (dataIx m.dataBase tau)) ::
    ts.map (trashTermPC m F))

end Folds

/-! ### The meaning of the steps -/

section Meaning
variable (C : Ctx) (env : ExecEnv) (ω : Oracle)

/-- The values a variable list gives to names: 0 for a name that is not bound, as `AExpr.eval`
    reads it. -/
abbrev valOf (V : Vars) (x : String) : U256 := (look V x).getD 0

/-- **What a call of a helper binds**, given the end of the helper's body: a call `let x := f(as)`
    of the helper `f`, whose one result is `z`, binds `x` to the value of `z` at the end of the
    body run from the parameters' values. Used by `qPow5_sem` and `qLimb7_sem`. -/
theorem call_sem (f : PFn) (hz : f.rets = ["z"]) (x : String) (as : List AExpr) (V W : Vars)
    (σ : Store) (hF : C.F.lookup f.name = some (PFn.sig f).2)
    (hW : semL C env ω (toACodeL f.body)
      (fnEnv (PFn.sig f).2 (as.map (AExpr.eval env V σ))) σ = .next W σ) :
    (ACode.call true [x] f.name as (toACodeL f.body)).sem C env ω V σ =
      .next ((x, valOf (restoreV (fnEnv (PFn.sig f).2 (as.map (AExpr.eval env V σ))) W) "z") :: V)
        σ := by
  simp only [ACode.sem, hF, hW, blockRes]
  simp only [PFn.sig, hz, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
    List.cons_append, List.nil_append, ite_true]

/-- **`q_pow5`**: with the helper in the table, `let x := q_pow5(a)` binds `x` to
    `a · (a² · a²)`. -/
theorem qPow5_sem (x : String) (a : AExpr) (V : Vars) (σ : Store)
    (hF : C.F.lookup qPow5PF.name = some (PFn.sig qPow5PF).2) :
    (ACode.call true [x] qPow5PF.name [a] (toACodeL qPow5PF.body)).sem C env ω V σ =
      .next ((x, let v := a.eval env V σ; mulR v (mulR (mulR v v) (mulR v v))) :: V) σ := by
  rw [call_sem C env ω qPow5PF rfl x [a] V _ σ hF rfl]
  rfl

/-- **The seven-limb helpers**: with the helper in the table, a call binds `x` to
    `a0 + c1·a1 + … + c6·a6`, summed from the left, with the coefficients `limb7Coeffs w`. -/
theorem qLimb7_sem (w : Bool) (x : String) (a0 a1 a2 a3 a4 a5 a6 : AExpr) (V : Vars) (σ : Store)
    (hF : C.F.lookup (qLimb7PF w).name = some (PFn.sig (qLimb7PF w)).2) :
    (ACode.call true [x] (qLimb7PF w).name [a0, a1, a2, a3, a4, a5, a6]
        (toACodeL (qLimb7PF w).body)).sem C env ω V σ =
      .next ((x, ((limb7Coeffs w).zip ([a1, a2, a3, a4, a5, a6].map (AExpr.eval env V σ))).foldl
        (fun z t => addR z (mulR (BitVec.ofNat 256 t.1) t.2)) (a0.eval env V σ)) :: V) σ := by
  cases w
  · rw [call_sem C env ω (qLimb7PF false) rfl x _ V _ σ hF rfl]; rfl
  · rw [call_sem C env ω (qLimb7PF true) rfl x _ V _ σ hF rfl]; rfl

/-- **What a list of steps needs**: no step binds `r` (the later ones read it), and the helper table
    has each helper the steps call, as printed. The check refuses code whose helpers are not in
    the table; the emitter gives no value the name `r`. -/
def StepsOk (ss : List QStep) : Prop :=
  ∀ s ∈ ss, s.dst ≠ "r" ∧ ∀ f, s.helper = some f → C.F.lookup f.name = some (PFn.sig f).2

/-- The memory the denotation reads: address `p` is the word `dataIx D p` of the region `data`. -/
abbrev dataMem (D : Nat) (σ : Store) (p : Nat) : U256 := σ (.mem "data" (dataIx D p))

/-- The value of an operand's expression is its denotation, when `r` is the field's order. -/
theorem QArg.eval_px (a : QArg) (V : Vars) (σ : Store) (hr : look V "r" = some wordR) :
    a.px.toAExpr.eval env V σ = a.den (valOf V) := by
  cases a <;> simp [QArg.px, QArg.den, PExpr.toAExpr, AExpr.eval, mulR, hr, valOf]

/-- **One step**: it binds its name to its denotation, and changes nothing else. One case per form;
    the calls are `qPow5_sem` and `qLimb7_sem`. Used by `semL_steps`. -/
theorem sem_step (D : Nat) (s : QStep) (V : Vars) (σ : Store) (hr : look V "r" = some wordR)
    (hF : ∀ f, s.helper = some f → C.F.lookup f.name = some (PFn.sig f).2) :
    (s.toPCode D).toACode.sem C env ω V σ =
      .next ((s.dst, s.den (dataMem D σ) (valOf V)) :: V) σ := by
  have hp := fun a : QArg => a.eval_px env V σ hr
  cases s with
  | pow5 x a => exact qPow5_sem C env ω x (.var a) V σ (hF _ rfl)
  | limb7 w x a0 a1 a2 a3 a4 a5 a6 =>
      simp only [QStep.toPCode, PCode.toACode, List.map_cons, List.map_nil]
      rw [qLimb7_sem C env ω w x _ _ _ _ _ _ _ V σ (hF _ rfl)]
      cases w <;> simp [hp, QStep.den, QStep.dst, limb7Coeffs, PExpr.toAExpr, AExpr.eval, valOf]
  | fold x acc t e =>
      cases acc <;> simp [QStep.toPCode, PCode.toACode, ACode.sem, PExpr.toAExpr, AExpr.eval,
        QStep.den, QStep.dst, addR, mulR, hr, valOf]
  | _ => simp [QStep.toPCode, PCode.toACode, ACode.sem, PExpr.toAExpr, AExpr.eval, QStep.den,
      QStep.dst, addR, mulR, negR, hr, hp, valOf]

/-- **The steps, then more code.** As `semL_steps`, for steps followed by any code `cs`: running
    both is running `cs` with the steps' names bound. By induction on the list, `sem_step` at each
    step. Used by `semL_steps` and `sem_identEval`; it is also the form for the trash block, whose
    steps have code after them. -/
theorem semL_steps_then (D : Nat) (cs : List ACode) : ∀ (ss : List QStep) (V : Vars) (σ : Store),
    look V "r" = some wordR → StepsOk C ss →
    ∃ W, semL C env ω (toACodeL (ss.map (QStep.toPCode D)) ++ cs) V σ =
        semL C env ω cs (W ++ V) σ ∧
      W.map Prod.fst = (ss.map QStep.dst).reverse ∧
      ∀ x, valOf (W ++ V) x = stepsDen (dataMem D σ) ss (valOf V) x
  | [], V, σ, _, _ => ⟨[], rfl, rfl, fun _ => rfl⟩
  | s :: ss, V, σ, hr, hs => by
      -- run the first step, then the rest from the variables with the new name in front
      have h1 := hs s (by simp)
      have hr' : look ((s.dst, s.den (dataMem D σ) (valOf V)) :: V) "r" = some wordR := by
        simpa [look_cons, h1.1] using hr
      obtain ⟨W, hW, hn, hv⟩ := semL_steps_then D cs ss _ σ hr' fun t ht => hs t (by simp [ht])
      refine ⟨W ++ [(s.dst, s.den (dataMem D σ) (valOf V))], ?_, ?_, fun x => ?_⟩
      · simp only [List.map_cons, toACodeL, List.cons_append, semL,
          sem_step C env ω D s V σ hr h1.2, hW, List.append_assoc, List.nil_append]
      · simp [hn]
      · rw [List.append_assoc, List.cons_append, List.nil_append, hv x, stepsDen]
        congr 1
        funext y
        simp only [valOf, look_cons]
        split <;> rfl

/-- **Running the steps computes the denotation.** From variables `V` in which `r` is the field's
    order (`hr`), a list of steps as `StepsOk` asks (`hs`) ends normally with one more name per
    step, the last step's innermost, and every name `x` then has the value `stepsDen … x`; the
    store does not change.

    *Hypotheses.* `hr`: the main block binds `r` first and never assigns it. `hs`: see `StepsOk`.
    *Not said.* Nothing about addresses (the check does that: `data[dataIx D p]` is the word at `p`
    when `p` is in the region and aligned), and nothing about the circuit: that the denotation is
    the value of a gate expression is the compiler's theorem. A name that is read and not bound
    has the value 0 on both sides; the check refuses it.
    *Used by* the later statements on gate expressions. -/
theorem semL_steps (D : Nat) (ss : List QStep) (V : Vars) (σ : Store)
    (hr : look V "r" = some wordR) (hs : StepsOk C ss) :
    ∃ W, semL C env ω (toACodeL (ss.map (QStep.toPCode D))) V σ = .next (W ++ V) σ ∧
      W.map Prod.fst = (ss.map QStep.dst).reverse ∧
      ∀ x, valOf (W ++ V) x = stepsDen (dataMem D σ) ss (valOf V) x := by
  simpa [semL] using semL_steps_then C env ω D [] ss V σ hr hs

/-- **An identity's block writes the denotation of its result** into the scratch word `stack[0]` and
    changes nothing else: the names it binds are out of scope after it.

    *Hypotheses.* As `semL_steps`. *Not said.* The fold after the block (`mainFoldPC`,
    `selFoldPC`) is not in this statement. *Used by* the later statement on the numerator. -/
theorem sem_identEval (m : MainMap) (i : QIdent) (V : Vars) (σ : Store)
    (hr : look V "r" = some wordR) (hs : StepsOk C i.steps) :
    (identEvalPC m i).toACode.sem C env ω V σ =
      .next V (σ.set (.mem "stack" 0)
        (stepsDen (dataMem m.dataBase σ) i.steps (valOf V) i.res)) := by
  obtain ⟨W, hW, -, hv⟩ := semL_steps_then C env ω m.dataBase
    (toACodeL [.store (pm m.stack) "stack" 0 (pv i.res)]) i.steps V σ hr hs
  simp only [identEvalPC, PCode.toACode, toACodeL_append, ACode.sem, hW, ← hv i.res]
  simp [toACodeL, PCode.toACode, semL, ACode.sem, blockRes, restoreV, AExpr.eval, PExpr.toAExpr,
    valOf]

end Meaning

end Midfall.Ir.Qvm
