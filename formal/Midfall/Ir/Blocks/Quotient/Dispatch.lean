import Midfall.Ir.Helpers

/-!
# Midfall.Ir.Blocks.Quotient.Dispatch: the interpreter's loop head and its six small arms

## Purpose
The quotient interpreter reads a program stored in the key's payload, one instruction per loop
iteration: it fetches the opcode, advances the cursor and switches on the opcode. This file writes
the loop head, the fetch, and the arms of the six opcodes whose code has no loop, as decorated code
(`PCode`): one value, printed and proved about (SPEC §9, "Text"). The text test (`test/text`,
tests 10a, 10b) compares the print with the deployed contract. The five other arms of the deployed
interpreter (`0x21`, `0x19`, `0x1f`, `0x1b`, `0x0b`), the registers before the loop and every
proof are still to be written. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `QAnn`: the annotations of one iteration (what the generator knows about it).
* `fetchPC`: the opcode fetch.
* `spillPC`, `advPC`, `ptrPC`: the pieces the arms share.
* `pushMemU16PC`, `addPC`, `negPC`, `mulConstU8PC`, `memU16PC`: the arms.
* `smallKey`, `smallFmt`, `smallArm`: the case table of the six arms and the default.
* `dispatchPC`: the loop with a switch of the six cases and the default.

The fetch and one arm print (each line indented by 20)

```
let q_op := byte(0, mload(q_pc))
q_pc := add(q_pc, 1)

switch q_op
// VM 0x06 ADD: pop one spilled stack word and add it to q_top.
case 0x06 {
    // (two comment lines)
    q_sp := sub(q_sp, 0x20)
    q_top := addmod(mload(q_sp), q_top, r)
}
```

No address is printed in these arms: the stack and the constant table are reached through the
variables `q_sp` and `q_const_mptr`, which the code before the loop binds. The addresses an
iteration uses are therefore annotations, checked at generation against those variables' known
values.

| Slot | Use |
| --- | --- |
| `stack[depth]` | written by a push when a value is on top (`spillPC`) |
| `stack[depth - 1]` | read by `add` |
| `rgn[slot]` | the operand word read by `0x05`, `0x10`, `0x11` |
| read-only region | opcode, operands, constants |

## Main statements
* `fetchPC_toACode`, `pushMemU16PC_toACode`, `addPC_toACode`, `negPC_toACode`,
  `mulConstU8PC_toACode`, `memU16PC_toACode`: the pieces, decorations dropped (`rfl`).
* `dispatchPC_toACode`: the loop, decorations dropped (`rfl`).

## Proof strategy
`rfl`.

## Assumptions
None.

## References
SPEC §7.1 (the interpreter as checked code), §9 ("Text"); PLAN §3 decision 47; template
`proofs/solidity-verifier/templates/partials/quotient_numerator/QuotientNumeratorBlock.yul` lines
343–351 (loop head, fetch), 486–500 (`0x05`), 502–509 (`0x06`), 520–526 (`0x08`), 561–569
(`0x0d`), 590–598 (`0x10`), 600–607 (`0x11`), 1182–1185 (default); deployed contract lines
1608–1666 and 2476–2480.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- **The annotations of one iteration**: what the generator knows about the instruction it runs.
    None is printed; the check verifies each against the payload and the known variables. Fields an
    opcode does not use are arbitrary. -/
structure QAnn where
  /-- The opcode. -/
  op : Nat
  /-- The number of spilled stack words before the instruction. -/
  depth : Nat
  /-- The two-byte operand of `0x05`, `0x10`, `0x11`: a memory address. -/
  ptr : Nat
  /-- The region of the word at `ptr`. -/
  rgn : RegionName
  /-- The index of that word in `rgn`. -/
  slot : Nat
  /-- The one-byte operand of `0x0d`: an index into the constant table. -/
  cst : Nat
  /-- The constant at that index. -/
  cstW : Nat

/-- `q_pc := add(q_pc, k)`, `k` in decimal. -/
def advPC (k : Nat) : PCode := .assign "q_pc" (padd (pv "q_pc") (pd k))

/-- **The opcode fetch**: the byte at the cursor, then the cursor advanced by one. -/
def fetchPC (op : Nat) : List PCode :=
  [.pre [c' "The bytecode table is byte-addressed, but EVM memory",
         c' "loads whole words. `byte(0, mload(q_pc))` extracts the",
         c' "opcode at the current byte cursor; each case advances",
         c' "q_pc by exactly its operand width."]
     (.letE "q_op" (.rom .byte0 (pv "q_pc") op)),
   advPC 1]

/-- `if q_has_top { … }`: store the cached top at `stack[d]` and move the stack pointer up. -/
def spillPC (d : Nat) : PCode :=
  .ifNZ (pv "q_has_top") [.store (pv "q_sp") "stack" d (pv "q_top"),
    .assign "q_sp" (padd (pv "q_sp") (ph 0x20))] false

/-- `let q_ptr := shr(240, mload(q_pc))` and the cursor advanced by two: the two-byte operand,
    of value `p`; `t` are the comment lines before. -/
def ptrPC (t : List Trivia) (p : Nat) : List PCode :=
  [.pre t (.letE "q_ptr" (.rom (.top 2) (pv "q_pc") p)), advPC 2]

/-- **Opcode `0x05`**: push the memory word at the operand. -/
def pushMemU16PC (a : QAnn) : List PCode :=
  ptrPC [c' "Operand layout: u16 absolute memory pointer. The",
    c' "memory planner keeps the hot quotient frame below",
    c' "64 KiB when this compact form is emitted."] a.ptr ++
  [spillPC a.depth, .assign "q_top" (.load (pv "q_ptr") a.rgn a.slot),
   .assign "q_has_top" (pd 1)]

/-- **Opcode `0x06`**: pop one spilled word and add it to the top. -/
def addPC (a : QAnn) : List PCode :=
  [.pre [c' "The safety validator guarantees a spilled operand",
         c' "exists before ADD. q_top is the right operand."]
     (.assign "q_sp" (.op2 .sub (pv "q_sp") (ph 0x20))),
   .assign "q_top" (.op3 .addmod (.load (pv "q_sp") "stack" (a.depth - 1)) (pv "q_top") (pv "r"))]

/-- **Opcode `0x08`**: negate the top. -/
def negPC : List PCode :=
  [.pre [c' "addmod(0, r - x, r) maps zero back to zero and every",
         c' "nonzero scalar to its canonical additive inverse."]
     (.assign "q_top" (.op3 .addmod (pd 0) (.op2 .sub (pv "r") (pv "q_top")) (pv "r")))]

/-- **Opcode `0x0d`**: multiply the top by a word of the constant table, itself a part of the
    read-only region. -/
def mulConstU8PC (a : QAnn) : List PCode :=
  [.pre [c' "One-byte constant-index multiply, used by short",
         c' "affine chains after an initial PUSH."]
     (.letE "qconst" (.rom .byte0 (pv "q_pc") a.cst)),
   advPC 1,
   .assign "q_top" (pmulmod (pv "q_top")
     (.rom .word (padd (pv "q_const_mptr") (.op2 .shl (pd 5) (pv "qconst"))) a.cstW) (pv "r"))]

/-- **Opcodes `0x10` (`o = addmod`) and `0x11` (`o = mulmod`)**: combine the top with the memory
    word at the operand; `t` are the arm's comment lines. -/
def memU16PC (o : Op3) (t : List Trivia) (a : QAnn) : List PCode :=
  ptrPC t a.ptr ++
  [.assign "q_top" (.op3 o (pv "q_top") (.load (pv "q_ptr") a.rgn a.slot) (pv "r"))]

/-! ### The switch and the loop -/

/-- The six opcodes, in the order the arms are printed. -/
def smallKey : Nat → Nat
  | 0 => 0x05 | 1 => 0x06 | 2 => 0x08 | 3 => 0x0d | 4 => 0x10 | 5 => 0x11 | _ => 0

/-- How the cases are written: the comment line of each opcode, and the default's (index 6). -/
def smallFmt (j : Nat) : CaseFmt where
  pre := [c' <| match j with
    | 0 => "VM 0x05 PUSH_MEM_U16 (bytes): next two bytes are a short memory pointer."
    | 1 => "VM 0x06 ADD: pop one spilled stack word and add it to q_top."
    | 2 => "VM 0x08 NEG: replace q_top with its Fr negation."
    | 3 => "VM 0x0d MUL_CONST_U8: multiply q_top by a small constant-table slot."
    | 4 => "VM 0x10 ADD_MEM_U16: add a short memory load into q_top."
    | 5 => "VM 0x11 MUL_MEM_U16: multiply q_top by a short memory load."
    | _ => "Invalid generated bytecode should fail closed. 0x1a intentionally lands here."]

/-- The arms, in the order of `smallKey`; the default reverts. -/
def smallArm (a : QAnn) : Nat → List PCode
  | 0 => pushMemU16PC a
  | 1 => addPC a
  | 2 => negPC
  | 3 => mulConstU8PC a
  | 4 => memU16PC .addmod [c' "Operand layout: u16 pointer. The pointed word is an",
      c' "already range-checked Fr scalar in verifier memory."] a
  | 5 => memU16PC .mulmod [c' "In-place multiply by a planned memory word."] a
  | _ => [.revert0]

/-- **The interpreter loop with the six small arms**: `n` iterations, iteration `i` annotated by
    `a i`. -/
def dispatchPC (n : Nat) (a : Nat → QAnn) : PCode :=
  .forN n [] (.op2 .lt (pv "q_pc") (pv "q_end")) (fun _ => [])
    (fun i => fetchPC (a i).op ++
      [.pre [.blank] (.switch (pv "q_op") 6 smallKey (smallArm (a i)) smallFmt)]) .lineSp

/-! ### The erasures -/

/-- The fetch, decorations dropped. -/
theorem fetchPC_toACode (op : Nat) : toACodeL (fetchPC op) =
    [.letE "q_op" (.rom .byte0 (av "q_pc") op), .assign "q_pc" (aadd (av "q_pc") (al 1))] := rfl

/-- Opcode `0x05`, decorations dropped. -/
theorem pushMemU16PC_toACode (a : QAnn) : toACodeL (pushMemU16PC a) =
    [.letE "q_ptr" (.rom (.top 2) (av "q_pc") a.ptr), .assign "q_pc" (aadd (av "q_pc") (al 2)),
     .ifNZ (av "q_has_top") [.store (av "q_sp") "stack" a.depth (av "q_top"),
       .assign "q_sp" (aadd (av "q_sp") (al 0x20))],
     .assign "q_top" (.load (av "q_ptr") a.rgn a.slot), .assign "q_has_top" (al 1)] := rfl

/-- Opcode `0x06`, decorations dropped. -/
theorem addPC_toACode (a : QAnn) : toACodeL (addPC a) =
    [.assign "q_sp" (.op2 .sub (av "q_sp") (al 0x20)),
     .assign "q_top" (.op3 .addmod (.load (av "q_sp") "stack" (a.depth - 1)) (av "q_top")
       (av "r"))] := rfl

/-- Opcode `0x08`, decorations dropped. -/
theorem negPC_toACode : toACodeL negPC =
    [.assign "q_top" (.op3 .addmod (al 0) (.op2 .sub (av "r") (av "q_top")) (av "r"))] := rfl

/-- Opcode `0x0d`, decorations dropped. -/
theorem mulConstU8PC_toACode (a : QAnn) : toACodeL (mulConstU8PC a) =
    [.letE "qconst" (.rom .byte0 (av "q_pc") a.cst), .assign "q_pc" (aadd (av "q_pc") (al 1)),
     .assign "q_top" (.op3 .mulmod (av "q_top")
       (.rom .word (aadd (av "q_const_mptr") (.op2 .shl (al 5) (av "qconst"))) a.cstW)
       (av "r"))] := rfl

/-- Opcodes `0x10` and `0x11`, decorations dropped. -/
theorem memU16PC_toACode (o : Op3) (t : List Trivia) (a : QAnn) : toACodeL (memU16PC o t a) =
    [.letE "q_ptr" (.rom (.top 2) (av "q_pc") a.ptr), .assign "q_pc" (aadd (av "q_pc") (al 2)),
     .assign "q_top" (.op3 o (av "q_top") (.load (av "q_ptr") a.rgn a.slot) (av "r"))] := rfl

/-- **The loop, decorations dropped**: each iteration is the fetch, then the switch on the
    opcode over the arms' code. -/
theorem dispatchPC_toACode (n : Nat) (a : Nat → QAnn) : (dispatchPC n a).toACode =
    .forN n [] (.op2 .lt (av "q_pc") (av "q_end")) (fun _ => [])
      (fun i => toACodeL (fetchPC (a i).op) ++
        [.switch (av "q_op") 6 smallKey (fun j => toACodeL (smallArm (a i) j))]) := rfl

end Midfall.Ir
