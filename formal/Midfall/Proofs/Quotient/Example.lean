import Midfall.Proofs.Algebra.Word.Modexp
import Midfall.Proofs.Quotient.Correct
import Midfall.Proofs.Quotient.Total
import Midfall.Spec.Assumptions.Pairing

/-!
# Midfall.Proofs.Quotient.Example: the compiler's theorems on a small circuit

## Purpose
Tests of the statements about the quotient compiler, on a circuit with seven gate identities, two
selectors and a permutation. The circuit is compiled and run by the reference interpreter, and the
conclusions of `compile_correct`, `compile_wf` and `program_closed` are evaluated, for three ways to
split the gates between the text and the program. The condition `compilable` is evaluated on
circuits that must pass and on circuits that must not. At the end `compile_total` is applied to a
circuit of one gate, which shows that its hypotheses can be met. Layer: tests (SPEC §3).

## Main definitions
* `circuit`: a constraint system from its gates. `lay`: the addresses. `gates7`: the gates.
* `outcome`: compile, run, and evaluate the conclusions of the theorems.

## Main statements
* `one`: `compile_total` on one gate, with every hypothesis proved.
* `#guard`s: the values; the refusals.

## Proof strategy
Evaluation (`#guard`); for `one` the kernel evaluates the condition.

## Assumptions
None. (`#guard` runs compiled code and proves nothing.)

## References
The recorded circuits are compared by the test program `midfall-corpus --quotient`
(`test/corpus/QuotientProgram.lean`), which also evaluates `compilable` on each.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient.Example
open YulSemantics.EVM hiding Layout
open Midfall.Halo2 Midfall.Ir Midfall.Ir.Qvm Midfall.Gen.Quotient Midfall.Proofs.Algebra
open Midfall.Proofs.Algebra.Qvm

/-- The scalar field's order. -/
abbrev p : ℕ := Midfall.Assumptions.r

instance : Fact (Nat.Prime p) := by unfold p; infer_instance

/-! ### The circuit -/

/-- Advice query number `i`: column `i` in the current row. -/
def a (i : Nat) : Expression (Fr p) := .advice ⟨some i, i, .cur, ⟨0⟩⟩
/-- Fixed query number `i`: column `i`. Columns 0 and 1 are the simple selectors. -/
def f (i : Nat) : Expression (Fr p) := .fixed ⟨some i, i, .cur⟩
/-- A constant. -/
def c (k : Nat) : Expression (Fr p) := .constant (k : Fr p)

/-- A gate with the simple selector in column `sel`, or without one. -/
def gate (sel : Option Nat) (ps : List (Expression (Fr p))) : Gate (Fr p) :=
  { name := "", constraintNames := #[], polys := ps.toArray, queriedCells := #[]
    queriedSelectors := (sel.map fun s => ⟨s, true⟩).toList.toArray }

/-- **The circuit with these gates**: twelve advice columns, three fixed ones, and a permutation of
    `perm` columns. -/
def circuit (gs : List (Gate (Fr p))) (perm : Nat) : ConstraintSystem (Fr p) :=
  { ConstraintSystem.default with
    numFixedColumns := 3
    selectorFlags := #[⟨true, some 0⟩, ⟨true, some 1⟩]
    adviceQueries := ((List.range 12).map fun i => (⟨i, .advice ⟨⟨0⟩⟩⟩, .cur)).toArray
    fixedQueries := ((List.range 3).map fun i => (⟨i, .fixed⟩, .cur)).toArray
    gates := gs.toArray
    permutation := ⟨((List.range perm).map fun i => ⟨i, .advice ⟨⟨0⟩⟩⟩).toArray⟩ }

/-- The addresses: the data region starts at `0x1000`. -/
def lay : QLayout where
  fixed c _ := if c = 2 then some (0x1000 + 32 * 40) else none
  advice c _ := some (0x1000 + 32 * c)
  committed _ _ := none
  challenge _ := none
  token _ := 0x1000 + 32 * 41
  numCommitted := 1

/-- The interpreter's memory for a program: the key's tail fills the space up to `0x1000`. -/
def cfgOf (P : Program p) : QCfg where
  base := 0x100
  pre := [0] ++ P.consts
  chead := 1
  ndata := 64
  yIdx := 50
  nsel := 2
  ngap := 1
  npow := powerWords P.maxPower
  nstack := P.maxStack - 1
  tail := Array.replicate (0x1000 - (0x100 + 32 * (1 + P.consts.length) +
    32 * ((P.bytes.length + 31) / 32))) 0
  nident := P.natives

/-! ### The conclusions, evaluated -/

/-- The advice evaluations: small ones, zero, and the field's largest. -/
def ae : Array (Fr p) := #[3, 0, -1, 5, 7, 11, 13, 17, -2, 23, 29, 31]
/-- The fixed evaluations; those of the selectors are 1. -/
def fe : Array (Fr p) := #[1, 1, 37]
/-- The batching challenge. -/
def y : Fr p := 41

/-- What a native call does to the store: it adds the identity `i`. -/
def foldStore (i : Item p) (σ : Store) : Store := match i.target with
  | .main => σ.set (.mem "numer" 0) (Op3.addmod.eval
      (Op3.mulmod.eval (σ (.mem "numer" 0)) (frWord y) rW) (frWord i.val) rW)
  | .sel s => foldS rW (frWord y) s (i.gap.getD 0) (frWord i.val) σ

/-- **Compile, run, and evaluate the theorems' conclusions**: the program is well-formed; the main
    accumulator and the two buckets hold the folds of the Reference's values; the data region is
    unchanged; and the folds are the sums of powers of `y`. None when the compiler refuses. -/
def outcome (cs : ConstraintSystem (Fr p)) (forms : List Form) : Option (List Bool) := do
  let P ← (compile cs 5 lay forms).toOption
  let n ← (countsOf cs 5).toOption
  let prog ← toQL P.code
  let vs ← ((cs.gates.toList.flatMap (·.polys.toList)).mapM
    (Expression.evaluate (Expression.verifierCallbacks ae fe #[] #[]))).toOption
  let its := P.items vs
  let pv : List (Fr p) := (List.range n.perm).map fun i => (100 + i : Nat)
  let A := Accs.zero.foldAll y (its.take (forms.count .inline))
  let σ : Store := fun
    | .mem "data" i => if i = 40 then 37 else ((ae[i]?).map frWord).getD 5
    | .mem "spow" g => frWord (y ^ g)
    | .mem "sel" s => frWord (A.bucket s)
    | .mem "numer" 0 => frWord A.main
    | _ => 77
  let nat : NK → Nat → Store → Store := fun
    | .ident k, _, σ => (((nativeItems (forms.zip its))[k]?).map fun i => foldStore i σ).getD σ
    | .perm, _, σ => (onMain pv).foldl (fun σ i => foldStore i σ) σ
    | .lookup, _, σ => σ
  let σ' := (Qvm.run (cfgOf P) P.bytes.length nat rW (frWord y) prog 9 σ prog.length).2
  let B := A.foldAll y (its.drop (forms.count .inline) ++ onMain pv)
  let ids := (P.gates.map (·.target)).zip vs ++ pv.map fun v => (Target.main, v)
  return [wf (cfgOf P) prog, σ' (.mem "numer" 0) == frWord B.main,
    σ' (.mem "sel" 0) == frWord (B.bucket 0), σ' (.mem "sel" 1) == frWord (B.bucket 1),
    (List.range 64).all fun i => σ' (.mem "data" i) == σ (.mem "data" i),
    B.main == batched y .main ids,
    P.tails.zipIdx.all fun t => B.bucket t.2 * y ^ t.1 == batched y (.sel t.2) ids]

/-- Seven scaled words. -/
def seven : List (Expression (Fr p)) := (List.range 7).map fun i => .scaled (a i) (3 + i : Nat)
/-- A cube: plain code. -/
def g1 : Expression (Fr p) :=
  .product (f 0) (.sum (.product (a 0) (.product (a 0) (a 0))) (.negated (a 3)))
/-- `modarith7` with a condition, a constant, seven words, a word and a product. -/
def g2 : Expression (Fr p) := .product (f 1) (.product (f 2)
  (.sum (.sum (seven.foldl .sum (.product (a 8) (a 9))) (a 11)) (c 5)))
/-- `modarith7` with a row. -/
def g3 : Expression (Fr p) := .product (f 1) (.product (f 2)
  (.sum (.product (a 0) (seven.foldl .sum (c 0))) (.product (a 8) (a 9))))
/-- `push_const_u8`, `mul`, `add_const_u8`, `add_mul_mem_mem`: none of them in the deployed
    program. -/
def g4 : Expression (Fr p) := .product (f 0) (.sum (.product (.sum (a 0) (c 6)) (.sum (a 1) (a 2)))
  (.product (a 4) (a 5)))
/-- The seven identities: two without a selector, then those of three gates. -/
def gates7 : List (Gate (Fr p)) :=
  [gate none [a 0, a 1], gate (some 0) [g1, g4], gate (some 1) [g2, g3], gate (some 0) [g1]]
/-- Everything holds. -/
def good : Option (List Bool) := some (List.replicate 7 true)

-- Three ways to split the gates: inline before native before bytecode, and mixed.
#guard outcome (circuit gates7 2)
  [.inline, .inline, .bytecode, .native, .bytecode, .bytecode, .bytecode] = good
#guard outcome (circuit gates7 2)
  [.inline, .native, .bytecode, .bytecode, .native, .native, .bytecode] = good
#guard outcome (circuit gates7 2) (List.replicate 2 .inline ++ List.replicate 5 .bytecode) = good
-- No power of `y` is needed: the table of powers has no word.
#guard outcome (circuit [gate none [a 0], gate (some 0) [g1]] 0) [.inline, .bytecode] = good
-- No gate at all.
#guard outcome (circuit [] 0) [] = good

/-! ### The condition for success -/

/-- The condition, for this circuit's addresses. -/
def ok (gs : List (Gate (Fr p))) (forms : List Form) : Bool := compilable (circuit gs 2) 5 lay forms

/-- `n` gates that each add a constant of its own to a product. -/
def many (n : Nat) : List (Gate (Fr p)) := (List.range n).map fun i =>
  gate (some 0) [.product (f 0) (.sum (.product (.sum (a 0) (a 1)) (.sum (a 0) (a 2))) (c (i + 2)))]

#guard ok gates7 (List.replicate 2 .inline ++ List.replicate 5 .bytecode)
-- 255 constants and the 1 of the selector are 256; one more is too many.
#guard ok (many 255) (List.replicate 255 .bytecode)
#guard !ok (many 256) (List.replicate 256 .bytecode)
-- A gate without a selector in the program needs `fold_main`; native it does not.
#guard !ok [gate none [a 0]] [.bytecode] && ok [gate none [a 0]] [.native]
-- A fifth power of a sum needs an instruction that is refused.
#guard !ok [gate (some 0) [let s := Expression.sum (a 0) (a 1)
  .product (.product s s) (.product s (.product s s))]] [.bytecode]
-- An address of more than two bytes.
#guard !compilable (circuit [gate (some 0) [g1]] 2) 5
  { lay with advice := fun c _ => some (0x10000 + 32 * c) } [.bytecode]
-- A form too few; an inline gate after another one; a query whose number is not the key's.
#guard !ok [gate (some 0) [g1]] [] && !ok gates7 (List.replicate 6 .bytecode ++ [.inline])
#guard !ok [gate (some 0) [.advice ⟨some 1, 0, .cur, ⟨0⟩⟩]] [.native]

/-! ### The theorem applied -/

/-- **`compile_total` on one gate**: no hypothesis is left. -/
theorem one : ∃ P prog,
    compile (circuit [gate (some 0) [.product (f 0) (a 0)]] 0) 5 lay [.bytecode] = .ok P ∧
    toQL P.code = some prog :=
  compile_total (by decide) (by decide +kernel)

end Midfall.Proofs.Quotient.Example
