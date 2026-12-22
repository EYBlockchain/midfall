import Midfall.Gen.Plan.Quotient.Gate
import Midfall.Gen.Plan.Quotient.Program
import Midfall.Gen.Quotient

/-!
# Midfall.Gen.Plan.Quotient.Choice: which gates are generated as Yul

## Purpose
A gate's identity can be bytecode for the interpreter or Yul that the interpreter calls. Yul is
faster and longer. The generator picks at most four gates for Yul, so that the estimated gas saved
is largest within a budget of source bytes. This file makes the same choice as Rust, from the same
numbers. Layer 3 (`Gen`) of SPEC §5.3.

**No theorem depends on the choice**: `compile` takes it as an argument and every choice gives a
correct verifier. A wrong choice shows as a contract that differs from Rust's, nothing else. So this
file is tested, not proved.

## Main definitions
* `estMap`, `estLines`: the made-up memory map of the estimate, and the lines of a gate as Rust
  prints them for it.
* `linesBytes`, `linesGas`: the length and the estimated gas of the lines.
* `instrGas`: the estimated gas of an instruction.
* `Candidate`, `candidateOf`: the numbers of a gate.
* `byteBudget`: the budget.
* `Picked`, `Picked.better`, `pickBest`: a set of gates, the order on sets, the best one.
  `addCandidate`: one round of the table it is computed with.
* `chooseNative`: **the choice**: the numbers of the native gates, as `formsOf` takes them.

## The estimate
| Quantity | From |
| --- | --- |
| bytes of the Yul | the printed lines, one more for each line's end |
| gas of the Yul | how often a line has `mload(`, `mstore(`, `addmod(`, …; half of the sum |
| bytes of the bytecode | the gate alone, with an empty table of constants and gap 0 |
| gas of the bytecode | a number for each instruction |

The lines are those of the printer (`linesL` on the tree of `identPC`), not a second formula. The
numbers are not gas of any machine; they only rank the gates.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
Rust counts gates and bytes in 64-bit numbers; here they are natural numbers.

## References
`src/lowering/quotient.rs` of `proofs/solidity-verifier` at the pin `33281c58`: 464-692;
`src/lowering/config.rs`: 12, 19. SPEC §7.4; PLAN §3 decision 61.
-/
set_option autoImplicit false

namespace Midfall.Gen.Quotient
open Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2

/-! ### The estimate of the Yul -/

/-- **The memory map of the estimate** (Rust `native_identity_estimate_block`,
    `quotient.rs:601-619`): the scratch word at `0x1000`, the accumulator at `0x2000`, the powers of
    `y` at `0x2040`. The other addresses are not printed as numbers. -/
def estMap : MainMap where
  low := 0
  frame := 0
  vk := 0
  dataBase := 0
  sel := 0
  nsel := 0
  numer := 0x2000
  spow := 0x2040
  npow := 0
  stack := 0x1000
  top := 0

/-- **The lines of a gate for the estimate**: its block and its fold with the made-up map and, for a
    bucket, the gap 1; without indentation. -/
def estLines (e : NExpr) (t : Target) : List String :=
  (linesL 0 (toCstL (identPC estMap (gateIdent e t (some 1))))).map unindent

/-- The bytes of the lines, each with its end (`yul_block_source_bytes`, `quotient.rs:621-625`). -/
def linesBytes (ls : List String) : Nat := (ls.map fun l => l.length + 1).sum

/-- How often `w` stands in `l`. -/
def occurs (l w : String) : Nat := (l.splitOn w).length - 1

/-- The weight of each kind of call (`quotient.rs:628-641`). -/
def callGas : List (String × Nat) :=
  [("mload(", 8), ("mstore(", 10), ("addmod(", 38), ("mulmod(", 42), ("add(", 18), ("sub(", 18),
   ("mul(", 16)]

/-- **The estimated gas of the lines**: 4 for a line, and the weights of its calls; half of the sum
    (`estimate_native_yul_gas`, `quotient.rs:628-647`). -/
def linesGas (ls : List String) : Nat :=
  (ls.map fun l => 4 + (callGas.map fun c => c.2 * occurs l c.1).sum).sum / 2

/-! ### The estimate of the bytecode -/

/-- The estimated gas of the instructions of fixed cost, by opcode
    (`estimate_quotient_vm_gas`, `quotient.rs:660-692`). -/
def opGas : List (Nat × Nat) :=
  [(0x01, 54), (0x02, 56), (0x03, 60), (0x05, 48), (0x06, 38), (0x07, 42), (0x08, 24), (0x09, 42),
   (0x0a, 70), (0x0b, 92), (0x0c, 46), (0x0e, 46), (0x0d, 50), (0x0f, 50), (0x10, 48), (0x11, 52),
   (0x12, 78), (0x13, 66), (0x14, 70), (0x1c, 190), (0x1d, 260), (0x1e, 980), (0x20, 58)]

/-- **The estimated gas of an instruction** (`estimate_quotient_vm_gas`): a number for each opcode;
    for the forms of variable length a base and an amount per item or byte. A native call (0x19,
    0x1b, 0x1f) counts nothing. -/
def instrGas (i : CInstr) : Nat :=
  match i with
  | .base (.runProdConst ts) => 32 + 58 * ts.length
  | .runConstMem ts => 32 + 48 * ts.length
  | i => if i.op = 0x21 then 90 + 9 * i.encode.length
      else if i.op = 0x22 then 12 * i.encode.length
      else (opGas.lookup i.op).getD 0

/-! ### Candidates -/

/-- **The numbers of a gate** (Rust `NativeGateCandidate`). -/
structure Candidate where
  /-- The gate's number. -/
  gate : Nat
  /-- The bytes of its bytecode. -/
  vmBytes : Nat
  /-- The bytes of its Yul. -/
  yulBytes : Nat
  /-- The estimated gas that the Yul saves; 0 when it saves none. -/
  saved : Nat
  deriving Repr, DecidableEq

/-- The numbers of gate number `i`: its lowered polynomial `g` for the bytecode, `e` for the Yul
    (`native_gate_candidates`, `quotient.rs:480-498`). -/
def candidateOf {p : ℕ} (i : Nat) (g : GateId p) (e : NExpr) : Except CError Candidate := do
  let (code, _) ← identityC g (some 0) []
  let ls := estLines e g.target
  .ok { gate := i, vmBytes := (encodeC code).length, yulBytes := linesBytes ls
        saved := (code.map instrGas).sum - linesGas ls }

/-- The largest number of native gates (Rust `DEFAULT_QUOTIENT_NATIVE_GATES`, `config.rs:19`). -/
def nativeGates : Nat := 4

/-- **The budget**: the Yul bytes of the gates with the longest bytecode, the first `n`; of two
    gates with bytecode of one length the earlier one counts first
    (`default_native_gate_byte_budget`, `quotient.rs:500-528`). -/
def byteBudget (n : Nat) (cs : List Candidate) : Nat :=
  (((cs.mergeSort fun a b => decide (b.vmBytes ≤ a.vmBytes)).take n).map (·.yulBytes)).sum

/-! ### The best set -/

/-- **A set of gates** with its totals (Rust `NativeGateSelectionState`). -/
structure Picked where
  /-- The gas saved. -/
  saved : Nat := 0
  /-- The Yul bytes. -/
  bytes : Nat := 0
  /-- The gates, in increasing order. -/
  gates : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- The set with one more gate. -/
def Picked.add (s : Picked) (c : Candidate) : Picked :=
  ⟨s.saved + c.saved, s.bytes + c.yulBytes, s.gates ++ [c.gate]⟩

/-- **`a` is better than `b`**: more gas saved; then fewer bytes; then fewer gates; then the smaller
    list of numbers (`native_gate_selection_better`, `quotient.rs:582-598`). -/
def Picked.better (a b : Picked) : Bool :=
  if a.saved ≠ b.saved then b.saved < a.saved
  else if a.bytes ≠ b.bytes then a.bytes < b.bytes
  else if a.gates.length ≠ b.gates.length then a.gates.length < b.gates.length
  else a.gates < b.gates

/-- The better one of two entries of the table; the old one `a` when they are equal. -/
def betterEntry (a b : Option Picked) : Option Picked :=
  match a, b with
  | a, none => a
  | none, b => b
  | some a, some b => some (if b.better a then b else a)

/-- A row of the table: entry `u` is the best set of a fixed number of gates that uses `u` units of
    32 bytes. -/
abbrev Row := List (Option Picked)

/-- **One more candidate**, of `cost` units: a set of `k + 1` gates is an old one, or a set of `k`
    gates with the candidate. `rows` are the rows for 0, 1, 2, … gates. Rust updates the table in
    place, from the end, so that it reads old entries only (`quotient.rs:556-575`). -/
def addCandidate (rows : List Row) (c : Candidate) (cost : Nat) : List Row :=
  rows.take 1 ++ List.zipWith (fun below row =>
    List.zipWith betterEntry row (List.replicate cost none ++ below.map (Option.map (·.add c))))
    rows (rows.drop 1)

/-- **The best set of at most `n` gates within `budget` bytes** (`select_native_gate_candidates`,
    `quotient.rs:530-580`). Bytes are counted in units of 32, rounded up, for the budget and for
    each gate. A gate that saves nothing is left out. -/
def pickBest (n budget : Nat) (cs : List Candidate) : Picked :=
  if n = 0 ∨ budget = 0 then {} else
  let units := (budget + 31) / 32
  let empty : Row := List.replicate (units + 1) none
  let start := (some {} :: empty.drop 1) :: List.replicate n empty
  let rows := cs.foldl (init := start) fun rows c =>
    let cost := (c.yulBytes + 31) / 32
    if c.saved = 0 ∨ c.yulBytes = 0 ∨ units < cost then rows else addCandidate rows c cost
  rows.flatten.foldl (init := {}) fun best s => match s with
    | some s => if s.better best then s else best
    | none => best

/-! ### The choice -/

/-- **The numbers of all gates but the inline ones.** `gs` are the lowered gates, `es` their
    polynomials for the emitter, in the same order. -/
def allCandidates {p : ℕ} (gs : List (GateId p)) (es : List NExpr) :
    Except CError (List Candidate) :=
  (((gs.zip es).zipIdx).drop inlineGates).mapM fun x => candidateOf x.2 x.1.1 x.1.2

/-- **The choice of the native gates**, by their numbers in the list of all gates
    (`native_gate_indices`, `quotient.rs:464-478`). -/
def chooseNative {p : ℕ} (gs : List (GateId p)) (es : List NExpr) : Except CError (List Nat) := do
  let cs ← allCandidates gs es
  let n := min cs.length nativeGates
  .ok (pickBest n (byteBudget n cs) cs).gates

end Midfall.Gen.Quotient
