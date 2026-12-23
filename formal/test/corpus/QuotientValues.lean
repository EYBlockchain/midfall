import QuotientProgram

/-!
# QuotientValues: the compiler's code computes the value of the gates

## Purpose
The comparison with Rust (`QuotientProgram.lean`) sees only the gates that Rust put in the program,
and so only the forms these gates use. This test looks at the *meaning*: it compiles **every** gate
of every recorded circuit to bytecode, also those that Rust evaluates natively or inline, runs the
instructions on scalars, and compares with the value of the expression. It does the same with
expressions modelled on the Rust unit tests of the limb instructions, which use the forms no circuit
uses.
It is a check of the definitions before they are proved, at one choice of the memory's contents.

    .lake/build/bin/midfall-corpus --quotient-values corpus/pin-outputs [name …]

## Main definitions
* `memV`, `tokV`: made-up contents of the memory.
* `ma7V`, `stepV`, `runV`: the meaning of the instructions on scalars.
* `valueOk`: one expression. `foldsOk`: a whole program, with the accumulator and the buckets.
* `unitForms`: expressions modelled on the Rust unit tests, each with opcodes it must use.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
The meaning of the instructions is written here from the interpreter's template, for scalars. It is
not the meaning the proofs use (`Midfall/Proofs/Algebra/Meaning/Quotient/Run.lean`), which has only
the instructions of the interpreter.

## References
`src/lowering/tests.rs` of `proofs/solidity-verifier` at the pin `33281c58`, 2838-3290;
`docs/quotient-compiler-inventory.md` §3 (the instruction table).
-/

set_option autoImplicit false

namespace Midfall.Corpus

open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions
open Midfall.Gen.Quotient Midfall.Ir.Qvm
open YulSemantics.EVM (U256)

/-! ### Contents of the memory -/

/-- The scalar at address `q`: different for different addresses, and of no simple form. -/
def memV (q : Nat) : Fr r := ((7919 * (q + 1) + 104729 : Nat) : Fr r) ^ 12

/-- The scalar at the memory symbol `t`. -/
def tokV (t : Nat) : Fr r := ((15485863 * (t + 1) : Nat) : Fr r) ^ 11

/-- The value of a memory operand. -/
def opV : QMem → Fr r
  | .lit q => memV q
  | .token t => tokV t

/-! ### The instructions on scalars -/

/-- The sum of a list. -/
def sumV {α : Type} (l : List α) (f : α → Fr r) : Fr r := l.foldl (fun a x => a + f x) 0

/-- The value of `modarith7`; `k` is the constant table. -/
def ma7V (k : Nat → Fr r) (m : MA7) : Fr r :=
  let lin (ts : List (Nat × Nat)) := sumV ts fun t => k t.1 * memV t.2
  (match m.cond with | some q => memV q | none => 1) *
    ((match m.seed with | some c => k c | none => 0) + sumV m.lin lin +
      sumV m.rows (fun x => memV x.1 * lin x.2) +
      sumV m.pairs (fun x => pairV k x.1 x.2.1 x.2.2) + lin m.mems +
      sumV m.prods fun t => k t.1 * memV t.2.1 * memV t.2.2)
where
  /-- The sum of the forty-nine products of two limb vectors. -/
  pairV (k : Nat → Fr r) (l q : Nat) (cs : List Nat) : Fr r :=
    sumV (List.range 7) fun i => sumV (List.range 7) fun j =>
      k (cs.getD (i + j) 0) * memV (l + 32 * i) * memV (q + 32 * j)

/-- The state: the stack, the main accumulator, the buckets. -/
structure StV where
  /-- The stack, the top first. -/
  stack : List (Fr r)
  /-- The main accumulator. -/
  acc : Fr r
  /-- The buckets. -/
  buckets : Nat → Fr r

/-- One instruction; none when the stack does not allow it. `y` is the batching challenge, `cnt` the
    numbers of identities that the native calls stand for; their values are taken to be zero. -/
def stepV (k : Nat → Fr r) (y : Fr r) (cnt : Counts) (s : StV) (i : CInstr) : Option StV :=
  let push (v : Fr r) := some { s with stack := v :: s.stack }
  let top (f : Fr r → Fr r) := match s.stack with
    | v :: t => some { s with stack := f v :: t }
    | [] => none
  let two (f : Fr r → Fr r → Fr r) := match s.stack with
    | v :: w :: t => some { s with stack := f w v :: t }
    | _ => none
  let prod (t : Nat × Nat × Nat) := memV t.1 * memV t.2.1 * k t.2.2
  match i with
  | .base (.pushMem q) | .pushMemU32 q => push (memV q)
  | .base .add => two (· + ·)
  | .base .neg => top (- ·)
  | .base (.mulConstU8 c) | .mulConst c => top (· * k c)
  | .base (.addMemU16 q) => top (· + memV q)
  | .base (.mulMemU16 q) => top (· * memV q)
  | .base (.modarith7 m) => push (ma7V k m)
  | .base (.foldSelector b g) => match s.stack with
    | [v] => some ⟨[], s.acc * y, fun b' =>
        if b' = b then (if g = 0 then s.buckets b else s.buckets b * y ^ g) + v else s.buckets b'⟩
    | _ => none
  | .foldMain => match s.stack with
    | [v] => some ⟨[], s.acc * y + v, s.buckets⟩
    | _ => none
  | .base (.native .perm) => some { s with acc := s.acc * y ^ cnt.perm }
  | .base (.native .lookup) => some { s with acc := s.acc * y ^ cnt.lookup }
  | .base (.native (.ident _)) => none
  | .base (.pushConstU8 c) | .pushConst c => push (k c)
  | .pushToken t => push (tokV t)
  | .base .mul => two (· * ·)
  | .base (.addConstU8 c) | .addConst c => top (· + k c)
  | .addProdConst l q c => top (· + prod (l, q, c))
  | .base (.addConstMem q c) => top (· + memV q * k c)
  | .base (.addProd l q) => top (· + memV l * memV q)
  | .base (.runProdConst ts) => top (· + sumV ts prod)
  | .runConstMem ts => top (· + sumV ts fun t => memV t.1 * k t.2)
  | .affineSum ls ps => top (· + (sumV ls fun t => memV t.1 * k t.2) + sumV ps prod)
  | .base (.lin7 ts) => push (sumV ts fun t => k t.1 * memV t.2)
  | .row7 l ts => push (memV l * sumV ts fun t => k t.1 * memV t.2)
  | .pair7 l q cs => push (ma7V.pairV k l q cs)
  | .pow5 => top (· ^ 5)

/-- The instructions one after the other, from an empty stack and zero accumulators. -/
def runV (T : List U256) (y : Fr r) (cnt : Counts) (code : List CInstr) : Option StV :=
  let ks := (T.map fun w => ((w.toNat : Nat) : Fr r)).toArray
  code.foldlM (stepV (fun c => ks.getD c 0) y cnt) ⟨[], 0, fun _ => 0⟩

/-! ### The checks -/

/-- **One expression**: its code, before and after the runs are compacted, leaves its value and
    nothing else. The second component is the code; an error is a failure. -/
def valueOk (e : QExpr (Fr r)) : Bool × List CInstr :=
  match emitC (emitFuel e) e [] with
  | .error _ => (false, [])
  | .ok (code, T) => match compact code with
    | .error _ => (false, code)
    | .ok short =>
      let v := e.den opV
      let ok (c : List CInstr) := match runV T 0 ⟨0, 0, 0⟩ c with
        | some s => decide (s.stack = [v])
        | none => false
      (ok code && ok short, short)

/-- **A whole program**, with every gate in bytecode: after the tails, the accumulator and each
    bucket hold the sum of their identities, each times its power of `y`. The identities of the
    other families count as zero. None when the compiler refuses the gates that Rust evaluates
    natively. -/
def foldsOk (cs : ConstraintSystem (Fr r)) (deg : Nat) (L : QLayout) (gates : Nat) :
    Except String Bool := do
  let P ← (compile cs deg L (List.replicate gates .bytecode)).mapError fun e => s!"{repr e}"
  let cnt ← (countsOf cs deg).mapError fun e => s!"{repr e}"
  let y : Fr r := memV 12345
  let some s := runV P.consts y cnt P.code | throw "the program does not run"
  let n := P.gates.length + cnt.total
  let want (t : Target) : Fr r := sumV P.gates.zipIdx fun g =>
    if g.1.target = t then g.1.expr.den opV * y ^ (n - 1 - g.2) else 0
  return decide (s.acc * y ^ cnt.trash = want .main) &&
    P.tails.zipIdx.all fun t => decide (s.buckets t.2 * y ^ t.1 = want (.sel t.2))

/-! ### Expressions modelled on the Rust unit tests -/

/-- A small constant. -/
def kE (n : Nat) : QExpr (Fr r) := .const (n : Fr r)
/-- The word at `q`. -/
def mE (q : Nat) : QExpr (Fr r) := .mem (.lit q)
/-- The sum of a list, added to `a` from the left. -/
def sumE (a : QExpr (Fr r)) (l : List (QExpr (Fr r))) : QExpr (Fr r) := l.foldl .add a
/-- Seven words from `b` with coefficients from `k`. -/
def linE (k b : Nat) : List (QExpr (Fr r)) :=
  (List.range 7).map fun i => .mul (kE (k + i)) (mE (b + 32 * i))
/-- The forty-nine products of two vectors, with coefficients `k + i + j`. -/
def pairE (k l q : Nat) : List (QExpr (Fr r)) := (List.range 49).map fun n =>
  .mul (kE (k + n / 7 + n % 7)) (.mul (mE (l + 32 * (n / 7))) (mE (q + 32 * (n % 7))))

/-- **Expressions that use the forms no circuit uses**, each with the opcodes its code must have.
    The first eight are modelled on Rust's unit tests; the others reach the counted runs, the row
    and the pairwise block inside a longer sum, and long addresses. -/
def unitForms : List (String × QExpr (Fr r) × List Nat) :=
  let row := (List.range 7).map fun i => QExpr.mul (kE (5 + i)) (.mul (mE 0x440)
    (mE (0x500 + 32 * i)))
  let cube := QExpr.mul (mE 0xc00) (.mul (mE 0xc20) (mE 0xc40))
  let a := mE 0xa20
  let neg := QExpr.neg cube
  [ ("lin7", sumE (kE 0) (linE 3 0x300), [0x1c]),
    ("row", sumE (kE 0) row, [0x1d]),
    ("pairwise", sumE (kE 0) (pairE 9 0x620 0x820), [0x1e]),
    ("pow5", .mul (.mul a a) (.mul a (.mul a a)), [0x20]),
    ("a^4·b", .mul (.mul (.mul a a) a) (.mul a (mE 0xa80)), [0x11]),
    ("block + rest", sumE (kE 9) (cube :: linE 19 0xb00), [0x1c, 0x06]),
    ("condition", .mul (mE 0xd00) (sumE (kE 17) (linE 31 0xe00)), [0x21]),
    ("mixed", .mul (mE 0x1500) (sumE (kE 41) (linE 43 0x1300 ++
      [.mul (mE 0x1500) (sumE (kE 0) (linE 47 0x1700))] ++ pairE 53 0xf00 0x1100 ++
      [.mul (kE 97) (mE 0x1520), .mul (kE 101) (.mul (mE 0x1540) (mE 0x1560))])), [0x21]),
    ("row + rest", sumE cube row, [0x1d]),
    ("pairwise + rest", sumE cube (pairE 9 0x620 0x820), [0x1e]),
    ("run of words", sumE neg ((linE 3 0x300).take 5), [0x16]),
    ("run of products", sumE neg (row.take 5), [0x15]),
    ("mixed run", sumE neg (row.take 3 ++ (linE 3 0x300).take 3), [0x22]),
    ("three words", sumE neg ((linE 3 0x300).take 3), [0x13]),
    ("one product", sumE neg (row.take 1), [0x12]),
    ("square in a row", sumE cube ((row.take 6) ++ [.mul (mE 0x440) (mE 0x440)]), [0x1d]),
    ("long address", .add (.mul (mE 0x10000) (mE 0x40)) (.mem (.token 9)), [0x02, 0x11, 0x03]),
    ("fifth power of a sum", let s := QExpr.add (mE 0x40) (mE 0x60)
      .mul (.mul s (.add (mE 0x60) (mE 0x40))) (.mul s (.mul s s)), [0x20]) ]

/-! ### The run -/

/-- Every gate of every v1 circuit under `root` (or those named), and the unit forms. Exit code 0
    when every value is right. -/
def valuesMain (root : String) (only : List String) : IO UInt32 := do
  let mut bad := 0
  let mut done : List String := []
  for (n, e, want) in unitForms do
    let (ok, code) := valueOk e
    let ops := usedOps code
    let has := want.all ops.contains
    unless ok && has do bad := bad + 1
    IO.println s!"{n}: value {if ok then "right" else "WRONG"}, opcodes {ops.map hexS}{
      if has then "" else s!", expected {want.map hexS}"}; {tally (usesOf (emitFuel e) e)}"
  let dirs := (← System.FilePath.readDir root).filter fun d =>
    only.isEmpty || only.contains d.fileName
  for d in dirs.qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "vk.json").pathExists do continue
    match ← Case.read d.path with
    | .error e => bad := bad + (← notRead d.fileName e)
    | .ok c =>
      done := c.name :: done
      let cs := c.input.vk.cs
      let rec ← IO.ofExcept (← Recorded.read d.path)
      match layoutOf c rec with
      | .error e => IO.println s!"{c.name}: FAIL {e}"; bad := bad + 1
      | .ok L => match gateIds cs L with
        | .error e => IO.println s!"{c.name}: FAIL {repr e}"; bad := bad + 1
        | .ok gs =>
          let rs := gs.map fun g => valueOk g.expr
          let wrong := (rs.zipIdx.filter fun x => !x.1.1).map (·.2)
          let refused := (rs.zipIdx.filter fun x => (x.1.2.findSome? refusal).isSome).map (·.2)
          let folds := foldsOk cs c.input.vk.csDegree L gs.length
          let foldS := match folds with
            | .ok true => "right"
            | .ok false => "WRONG"
            | .error e => s!"not run: {e}"
          if let .ok false := folds then bad := bad + 1
          unless wrong.isEmpty do bad := bad + 1
          IO.println s!"{c.name}: {gs.length} gates, values \
            {if wrong.isEmpty then "right" else s!"WRONG at {wrong}"}; accumulator and buckets \
            {foldS}; gates that need a refused instruction {refused}"
          IO.println s!"  forms: {tally (gs.flatMap fun g => usesOf (emitFuel g.expr) g.expr)}"
  bad := bad + (← missing root only done (·.ownV1))
  IO.println s!"{done.length} circuits, {bad} failures"
  return if bad == 0 && !done.isEmpty then 0 else 1

end Midfall.Corpus
