import Midfall.Gen.Plan.Quotient.Consts
import Midfall.Ir.Qvm.Instr

/-!
# Midfall.Gen.Plan.Quotient.Instr: the compiler's instructions, with those not yet interpreted

## Purpose
The Rust compiler can emit thirty different instructions. The interpreter's instruction type
(`Midfall.Ir.Qvm.QInstr`) has the eighteen the circuits of version 1 use. The compiler needs all of
them, for two reasons: `ethereum-signature` uses one more (`fold_main`), and the choice of the gates
to evaluate natively *measures* the code a gate would have, also when that code is then not used
(`quotient.rs:643-692`). `CInstr` is `QInstr` plus the missing ones, with their bytes and their
effect on the stack. Layer 3 (`Gen`) of SPEC §5.3.

An instruction of the interpreter is here once, as `.base`. So an instruction that gets an arm, an
acceptance lemma and a meaning in the interpreter moves to `QInstr`, and its constructor here is
dropped. The end of the compiler (`Program.lean`) refuses the instructions no supported circuit
needs.

## Main definitions
* `CInstr`, `CInstr.op`, `CInstr.encode`, `encodeC`: instructions and their bytes.
* `CInstr.toQ`, `toQL`: the interpreter's instruction, when it has it.
* `CError`: why the compiler fails. `refusal`: the instructions that are not proved.
* `Effect`, `CInstr.effect`, `stepDepth`, `maxDepth`: the stack discipline and the depth needed.
* `usedOps`, `usedTokens`: which arms the generated interpreter must have.

## Main statements
None (definitions only).

## Proof strategy
Not applicable here. What an instruction does is defined for the proofs in
`Midfall/Proofs/Quotient/Machine.lean`. `stepDepth` is `stepAbs` of the interpreter with the top
register counted: depth `d` here is `spilled + 1` when the top is live, `0` when nothing is
(`wfFrom_ok`, `Midfall/Proofs/Quotient/Wf.lean`).

## Assumptions
None.

## Not covered
Opcode 0x04 (a memory symbol with an offset): no gate produces it, see `QMem`.

## References
`src/lowering/quotient_numerator/vm/mod.rs` of `proofs/solidity-verifier` at the pin `33281c58`:
563-593 (opcodes), 676-865 (the table), 1567-1587, 1648-1671 (operands of the leaf and product
forms), 1435-1485 (limb forms), 1861-1900 (run forms), 1922-1948 (`quotient_program_usage`),
1955-1973 and 2143-2207 (`validate_quotient_program`, `apply_quotient_stack_effect`). SPEC §7.4;
PLAN §3 decision 65.
-/
set_option autoImplicit false

namespace Midfall.Gen.Quotient
open Midfall.Ir.Qvm

/-! ### Instructions -/

/-- **An instruction the compiler can emit.** In brackets the Rust opcode. Constant operands `c` are
    positions in the constant table, `q`, `l`, `r` are byte addresses. "Top" is the top of the
    stack. -/
inductive CInstr
  /-- An instruction the interpreter has. -/
  | base (i : QInstr)
  /-- `push_const` [0x01]: push constant `c` (`u16`). -/
  | pushConst (c : Nat)
  /-- `push_mem_literal` [0x02]: push the word at `q` (`u32`). -/
  | pushMemU32 (q : Nat)
  /-- `push_mem_token` [0x03]: push the word at the memory symbol number `t`. -/
  | pushToken (t : Nat)
  /-- `fold_main` [0x0a]: multiply the main accumulator by `y` and add the top, which is
      consumed. -/
  | foldMain
  /-- `add_const` [0x0e]: add constant `c` (`u16`) to the top. -/
  | addConst (c : Nat)
  /-- `mul_const` [0x0f]: multiply the top by constant `c` (`u16`). -/
  | mulConst (c : Nat)
  /-- `add_mul_mem_mem_const_u8` [0x12]: add to the top the word at `l`, times the word at `r`,
      times constant `c`. -/
  | addProdConst (l r c : Nat)
  /-- `run_add_mul_const_u8_mem_u16` [0x16]: several `addConstMem`, as `(q, c)`. -/
  | runConstMem (ts : List (Nat × Nat))
  /-- `bilin7_row` [0x1d]: push the word at `l` times the sum of seven terms (constant,
      address). -/
  | row7 (l : Nat) (ts : List (Nat × Nat))
  /-- `bilin7_pairwise` [0x1e]: push the sum over `i, j < 7` of constant `cs[i+j]` times the word
      `i` from `l` times the word `j` from `r`; `cs` has thirteen entries. -/
  | pair7 (l r : Nat) (cs : List Nat)
  /-- `pow5` [0x20]: the top to the fifth power. -/
  | pow5
  /-- `affine_sum` [0x22]: several `addConstMem`, then several `addProdConst`. -/
  | affineSum (ls : List (Nat × Nat)) (ps : List (Nat × Nat × Nat))
  deriving DecidableEq, Repr

/-- The opcode byte (Rust `Q_OP_*`, `vm/mod.rs:563-593`). -/
def CInstr.op : CInstr → Nat
  | .base i => i.op
  | .pushConst _ => 0x01 | .pushMemU32 _ => 0x02 | .pushToken _ => 0x03 | .foldMain => 0x0a
  | .addConst _ => 0x0e | .mulConst _ => 0x0f | .addProdConst _ _ _ => 0x12
  | .runConstMem _ => 0x16 | .row7 _ _ => 0x1d | .pair7 _ _ _ => 0x1e | .pow5 => 0x20
  | .affineSum _ _ => 0x22

/-- A `u32` operand, big-endian. -/
def u32 (v : Nat) : List UInt8 := u16 (v / 65536) ++ u16 (v % 65536)

/-- The operand bytes of an `addConstMem` item: the address, then the constant
    (`vm/mod.rs:1658-1664`). -/
def itemConstMem (t : Nat × Nat) : List UInt8 := u16 t.1 ++ [UInt8.ofNat t.2]

/-- The operand bytes of an `addProdConst` item: the two addresses, then the constant
    (`vm/mod.rs:1650-1657`). -/
def itemProdConst (t : Nat × Nat × Nat) : List UInt8 := u16 t.1 ++ u16 t.2.1 ++ [UInt8.ofNat t.2.2]

/-- **The bytes of an instruction**: the opcode, then the operands, big-endian. For the
    interpreter's instructions they are `QInstr.encode`. -/
def CInstr.encode : CInstr → List UInt8
  | .base i => i.encode
  | .pushConst c => 0x01 :: u16 c
  | .pushMemU32 q => 0x02 :: u32 q
  | .pushToken t => [0x03, UInt8.ofNat t]
  | .foldMain => [0x0a]
  | .addConst c => 0x0e :: u16 c
  | .mulConst c => 0x0f :: u16 c
  | .addProdConst l r c => 0x12 :: itemProdConst (l, r, c)
  | .runConstMem ts => 0x16 :: (u16 ts.length ++ ts.flatMap itemConstMem)
  | .row7 l ts => 0x1d :: (u16 l ++ linBytes ts)
  | .pair7 l r cs => 0x1e :: (u16 l ++ u16 r ++ cs.map UInt8.ofNat)
  | .pow5 => [0x20]
  | .affineSum ls ps => 0x22 :: (u16 ls.length ++ u16 ps.length ++ ls.flatMap itemConstMem ++
      ps.flatMap itemProdConst)

/-- The bytes of a program, before it is padded to whole words. -/
def encodeC (code : List CInstr) : List UInt8 := code.flatMap CInstr.encode

/-- The interpreter's instruction, if it has it: the same operands in the same order. -/
def CInstr.toQ : CInstr → Option QInstr
  | .base i => some i
  | _ => none

/-- The program for the interpreter, if it has every instruction of it. -/
def toQL (code : List CInstr) : Option (List QInstr) := code.mapM CInstr.toQ

/-! ### Errors -/

/-- **Why the compiler fails.** Every `panic`, `expect` and `assert` of the Rust code on this path,
    the refusals of forms that are not proved, and the errors of the Lean port that stand for a
    situation Rust cannot be in. -/
inductive CError
  /-- An error of the lowering or of the plain emission; `QError.opcode op` when the program needs
      an instruction no supported circuit needs (PLAN §3 decision 65). -/
  | expr (e : QError)
  /-- A constant had a one-byte slot when a fused form was chosen, and lost it because the code
      emitted before it filled the table (Rust `expect("const slot checked")`,
      `vm/mod.rs:1590-1664`; inventory §11, finding 1). -/
  | constSlot
  /-- An address does not fit four bytes. Rust cuts it down without a check (`vm/mod.rs:2442`;
      inventory §11, finding 10). -/
  | address (q : Nat)
  /-- A run of fused additions is too long for one counted instruction. Rust splits it; no circuit
      comes near. -/
  | longRun
  /-- The bound on the depth of the emission was too small. Not an error of Rust; see
      `emitFuel`. -/
  | fuel
  /-- The gate's simple selector is not one of the key's simple-selector columns (Rust
      `expect("selector column present")`, `quotient.rs:779-785`). -/
  | selectorColumn (col : Nat)
  /-- More than 256 selector buckets are needed (Rust `assert`, `vm/mod.rs:1144-1147`). -/
  | selectorIndex (idx : Nat)
  /-- A distance between two identities of one selector does not fit two bytes (Rust `assert`,
      `vm/mod.rs:1148-1151`). -/
  | gap (g : Nat)
  /-- The number of a native gate does not fit two bytes (Rust `assert` in `u16`,
      `vm/mod.rs:1769-1772`). -/
  | nativeIndex (k : Nat)
  /-- The list that says how each gate is evaluated does not have one entry per gate. Rust computes
      that list, here it is an argument. -/
  | formCount (gates forms : Nat)
  /-- A gate evaluated before the interpreter's loop comes after one that is not. The order of the
      identities would change. Rust takes a prefix (`quotient.rs:375-377`). -/
  | inlineOrder
  /-- The degree of the constraint system is below 3, so that a permutation set has no column (Rust
      underflows or divides by zero, `protocol/mod.rs:334-339`; with degree 2 and no column in
      the permutation it does not). -/
  | degree (d : Nat)
  /-- The number of chunks of a lookup cannot be computed (Rust panics in `num_chunks`,
      `protocol/mod.rs:341-345`). -/
  | lookupChunks (i : Nat)
  /-- A `modarith7` has a group of products of two limb vectors, which is not to be proved
      (PLAN §3 decision 65). -/
  | pairGroup
  /-- The code breaks the stack discipline at this instruction (Rust
      `validate_quotient_program`, `vm/mod.rs:1955-1973`). -/
  | stack (index : Nat)
  /-- The generated lines of an identity read the name `x`, which no line before binds. The fusion
      of a seven-limb chain removes the chain's names, also when a later line reads one of them;
      Rust then prints a contract that does not compile (F20). -/
  | unbound (x : String)
  /-- The layout does not give as many words of this kind as the key needs. Rust computes them
      together (`encoding/mod.rs:380-520`), here they are an argument. -/
  | words (what : String)
  /-- An address is outside the range in which the choice of the native gates and the length of the
      program do not depend on it (see `Midfall.Gen.Plan.Quotient.Parts`). -/
  | addressRange (q : Nat)
  /-- The memory map given is not the one that the program needs: this region starts elsewhere. -/
  | memoryMap (region : String)
  deriving DecidableEq, Repr

/-- An error of the first passes, as an error of the compiler. -/
def liftQ {α : Type} : Except QError α → Except CError α := Except.mapError .expr

/-- **Why an instruction is refused**, if it is: no circuit of the corpus and not Nightfall uses it,
    and it is not to be proved (PLAN §3 decision 65). -/
def refusal : CInstr → Option CError
  | .base (.modarith7 m) => if m.proved then none else some .pairGroup
  | .base _ | .foldMain => none
  | i => some (.expr (.opcode i.op))

/-! ### Stack discipline -/

/-- **What an instruction does to the stack** (Rust `apply_quotient_stack_effect`,
    `vm/mod.rs:2143-2207`). -/
inductive Effect
  /-- One word more. -/
  | push
  /-- Two words are replaced by one. -/
  | binary
  /-- The top is changed in place. -/
  | inPlace
  /-- The only word is consumed. -/
  | fold
  /-- The stack must be empty and stays so. -/
  | native
  deriving DecidableEq, Repr

/-- The effect of an instruction. -/
def CInstr.effect : CInstr → Effect
  | .base (.pushMem _) | .base (.pushConstU8 _) | .base (.lin7 _) | .base (.modarith7 _)
  | .pushConst _ | .pushMemU32 _ | .pushToken _ | .row7 _ _ | .pair7 _ _ _ => .push
  | .base .add | .base .mul => .binary
  | .base .neg | .base (.addConstU8 _) | .base (.mulConstU8 _) | .base (.addConstMem _ _)
  | .base (.addProd _ _) | .base (.runProdConst _) | .base (.addMemU16 _) | .base (.mulMemU16 _)
  | .addConst _ | .mulConst _ | .addProdConst _ _ _ | .runConstMem _ | .pow5
  | .affineSum _ _ => .inPlace
  | .base (.foldSelector _ _) | .foldMain => .fold
  | .base (.native _) => .native

/-- The number of words on the stack after an instruction, from `d` words; none when the
    instruction is not allowed there. -/
def stepDepth (d : Nat) (i : CInstr) : Option Nat :=
  match i.effect with
  | .push => some (d + 1)
  | .binary => if 2 ≤ d then some (d - 1) else none
  | .inPlace => if 1 ≤ d then some d else none
  | .fold => if d = 1 then some 0 else none
  | .native => if d = 0 then some 0 else none

/-- **The largest number of words on the stack** along `code`, started with `d` words, the largest
    so far being `m` and the first instruction having number `n`; an error at the first instruction
    that is not allowed, or at the end if a word is left (Rust `validate_quotient_program`,
    `vm/mod.rs:1955-1973`). The word in the top register counts. -/
def maxDepth (n d m : Nat) : List CInstr → Except CError Nat
  | [] => if d = 0 then .ok m else .error (.stack n)
  | i :: is => match stepDepth d i with
    | some d' => maxDepth (n + 1) d' (max m d') is
    | none => .error (.stack n)

/-! ### Usage -/

/-- The numbers of a list in increasing order, each once (Rust `push_unique_u8`,
    `vm/mod.rs:1943-1948`). -/
def sortedSet (l : List Nat) : List Nat := l.eraseDups.mergeSort (fun a b => decide (a ≤ b))

/-- **The opcodes of a program**, in increasing order: the arms the generated interpreter gets
    (Rust `quotient_program_usage`, `vm/mod.rs:1922-1940`). -/
def usedOps (code : List CInstr) : List Nat := sortedSet (code.map CInstr.op)

/-- **The memory symbols of a program**, in increasing order. -/
def usedTokens (code : List CInstr) : List Nat :=
  sortedSet (code.filterMap fun | .pushToken t => some t | _ => none)

end Midfall.Gen.Quotient
