import Midfall.Ir.Blocks.Quotient.Modarith7

/-!
# Midfall.Ir.Blocks.Quotient.Dispatch: the interpreter's switch and loop

## Purpose
The quotient interpreter's loop: one iteration fetches the opcode, advances the cursor and
switches on the opcode over the eleven arms the deployed contract has, and the `default` that
reverts. An iteration is annotated from the abstract state (`QAbs`) and the instruction; the text
does not depend on them, so every iteration erases to the same Yul (the check compares them).
Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `qKeys`, `qFmt`, `qArmsPC`: the case values, the comment lines before each case, the arms.
* `armIdx`: the arm an instruction selects; `foldArgs`: the operands of a `fold_selector`.
* `fetchPC`: the opcode fetch.
* `iterPC`: one iteration.
* `qLoopPC`: the loop, one iteration per instruction of the program.

The loop prints (indented by 16)

```
for { } lt(q_pc, q_end) { } {
    // (four comment lines)
    let q_op := byte(0, mload(q_pc))
    q_pc := add(q_pc, 1)

    switch q_op
    // VM 0x05 PUSH_MEM_U16 (bytes): next two bytes are a short memory pointer.
    case 0x05 {
```

The cases are in the template's order, not in the order of the opcodes: `0x05`, `0x06`, `0x08`,
`0x0d`, `0x10`, `0x11`, `0x21`, `0x19`, `0x1f`, `0x1b`, `0x0b`. The template prints only the arms
its program uses (`op_usage`); these eleven are the ones the deployed program uses.

## Main statements
* `selSw_op`: the switch selects the instruction's arm.
* `iterPC_toACode`, `qLoopPC_toACode`: the iteration and the loop, decorations dropped (`rfl`).

## Proof strategy
`rfl`.

## Assumptions
None. The generated bodies of the native arms are the parameter `nb`.

## References
SPEC §7.1, §9 ("Text"); PLAN §3 decision 47; template `QuotientNumeratorBlock.yul` lines 343–351
(loop head, fetch), 753–768 and 888 (the comment before `0x21`), 1182–1186 (default); deployed
contract lines 1608–2480.
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm

/-- The case values, in the order the arms are printed. -/
def qKeys : Nat → Nat
  | 0 => 0x05 | 1 => 0x06 | 2 => 0x08 | 3 => 0x0d | 4 => 0x10 | 5 => 0x11 | 6 => 0x21 | 7 => 0x19
  | 8 => 0x1f | 9 => 0x1b | 10 => 0x0b | _ => 0

/-- How the cases are written: the comment lines before each, and before the default (index
    11). -/
def qFmt (j : Nat) : CaseFmt where
  pre := match j with
    | 0 => [c' "VM 0x05 PUSH_MEM_U16 (bytes): next two bytes are a short memory pointer."]
    | 1 => [c' "VM 0x06 ADD: pop one spilled stack word and add it to q_top."]
    | 2 => [c' "VM 0x08 NEG: replace q_top with its Fr negation."]
    | 3 => [c' "VM 0x0d MUL_CONST_U8: multiply q_top by a small constant-table slot."]
    | 4 => [c' "VM 0x10 ADD_MEM_U16: add a short memory load into q_top."]
    | 5 => [c' "VM 0x11 MUL_MEM_U16: multiply q_top by a short memory load."]
    | 6 => [c' "Limb-aware opcodes are opt-in compact forms for",
            c' "structurally recognized non-SHA foreign-field shapes.",
            c' "Coefficients are indexes into q_const_mptr, which is",
            c' "generated from VK/program data, never from proof",
            c' "calldata.",
            c' "",
            c' "Rust source shape:",
            c' "  proofs/src/plonk/mod.rs::partially_evaluate_identities",
            c' "  circuits/src/field/foreign/util.rs::{sum_exprs,pair_wise_prod}",
            c' "  circuits/src/field/foreign/params.rs::{base_powers,double_base_powers}",
            c' "",
            c' "\"Foreign field\" means the circuit represents elements",
            c' "modulo another modulus m as 7 limbs in base",
            c' "2^LOG2_BASE. The verifier does not switch fields; it",
            c' "evaluates the lowered identity over BLS12-381 Fr, using",
            c' "Fr coefficients equal to base^i mod m or base^(i+j) mod m.",
            c' "VM 0x21 MODARITH7: byte-only fused affine 7-limb foreign-field/ECC identity."]
    | 7 => [c' "Native permutation callback. It evaluates the",
            c' "permutation identities from permutation.rs at this exact",
            c' "VM position, preserving the Rust identity order while",
            c' "avoiding a large interpreted product loop.",
            c' "VM 0x19 NATIVE_PERMUTATION: marker for the generated permutation callback."]
    | 8 => [c' "Native lookup callback. This whole-family opcode",
            c' "evaluates the LogUp boundary, helper-chunk, and",
            c' "accumulator identities at this VM position, preserving",
            c' "the Rust y-batch order while avoiding many interpreted",
            c' "product-loop opcodes.",
            c' "VM 0x1f NATIVE_LOOKUP: marker for the generated LogUp lookup callback."]
    | 9 => [c' "Native callbacks are generated only for the heaviest",
            c' "recognized Midfall gate identities. All other gate and",
            c' "non-native identity arithmetic remains in",
            c' "the compact q_program VM above, preserving the Rust",
            c' "`partially_evaluate_identities` order.",
            c' "VM 0x1b NATIVE_IDENTITY: marker for generated heavy-gate callbacks."]
    | 10 => [c' "VM 0x0b FOLD_SELECTOR: consume q_top into one simple-selector bucket."]
    | _ => [c' "Invalid generated bytecode should fail closed. 0x1a intentionally lands here."]

/-- The arm an instruction selects. -/
def armIdx : QInstr → Nat
  | .pushMem _ => 0 | .add => 1 | .neg => 2 | .mulConstU8 _ => 3 | .addMemU16 _ => 4
  | .mulMemU16 _ => 5 | .modarith7 _ => 6 | .native .perm => 7
  | .native .lookup => 8 | .native (.ident _) => 9 | .foldSelector _ _ => 10

/-- **The switch selects the instruction's arm**: its opcode is that arm's key and no earlier
    one's. -/
theorem selSw_op (i : QInstr) : selSw 11 qKeys (BitVec.ofNat 256 i.op) = armIdx i := by
  cases i with
  | native n => cases n <;> rfl
  | _ => rfl

/-- The bucket and the power of a `fold_selector` (0 for any other instruction). -/
def foldArgs : QInstr → Nat × Nat
  | .foldSelector idx gap => (idx, gap)
  | _ => (0, 0)

section
variable (cfg : QCfg) (len : Nat) (ro : Rom) (nb : NK → List PCode)

/-- **The arms of an iteration** at abstract state `a`, instruction `i`: the selected arm is
    annotated from `i`, the others carry default annotations (they are never checked); arm 11 is
    the `default`. -/
def qArmsPC (a : QAbs) (i : QInstr) : Nat → List PCode
  | 0 => pushMemU16PC cfg len a.depth (match i with | .pushMem p => p | _ => 0)
  | 1 => addPC a.depth
  | 2 => negPC
  | 3 => mulConstU8PC cfg (match i with | .mulConstU8 c => c | _ => 0)
  | 4 => memU16PC cfg len .addmod [c' "Operand layout: u16 pointer. The pointed word is an",
      c' "already range-checked Fr scalar in verifier memory."]
      (match i with | .addMemU16 p => p | _ => 0)
  | 5 => memU16PC cfg len .mulmod [c' "In-place multiply by a planned memory word."]
      (match i with | .mulMemU16 p => p | _ => 0)
  | 6 => modarith7PC cfg len ro a.off a.depth
      (match i with | .modarith7 m => m | _ => ⟨none, none, [], [], [], [], []⟩)
  | 7 => nativePermPC cfg len (nb .perm)
  | 8 => nativeLookupPC cfg len (nb .lookup)
  | 9 => nativeIdentPC cfg len nb (match i with | .native (.ident k) => k | _ => 0)
  | 10 => foldSelectorPC cfg len (foldArgs i).1 (foldArgs i).2
  | _ => [.revert0]

/-- **The opcode fetch**: the byte at the cursor, then the cursor advanced by one. -/
def fetchPC (op : Nat) : List PCode :=
  [.pre [c' "The bytecode table is byte-addressed, but EVM memory",
         c' "loads whole words. `byte(0, mload(q_pc))` extracts the",
         c' "opcode at the current byte cursor; each case advances",
         c' "q_pc by exactly its operand width."]
     (.letE "q_op" (.rom .byte0 (pv "q_pc") op)),
   advPC 1]

/-- **One iteration** at abstract state `a`, instruction `i`: the fetch, then the switch. -/
def iterPC (a : QAbs) (i : QInstr) : List PCode :=
  fetchPC i.op ++
  [.pre [.blank] (.switch (pv "q_op") 11 qKeys (qArmsPC cfg len ro nb a i) qFmt)]

/-- An iteration, decorations dropped. -/
theorem iterPC_toACode (a : QAbs) (i : QInstr) : toACodeL (iterPC cfg len ro nb a i) =
    [.letE "q_op" (.rom .byte0 (av "q_pc") i.op), .assign "q_pc" (aadd (av "q_pc") (al 1)),
     .switch (av "q_op") 11 qKeys (fun j => toACodeL (qArmsPC cfg len ro nb a i j))] := rfl

end

/-- **The interpreter loop**: `for { } lt(q_pc, q_end) { } { … }`, one iteration per instruction,
    iteration `j` annotated by the abstract state before instruction `j`. -/
def qLoopPC (cfg : QCfg) (prog : List QInstr) (nb : NK → List PCode) : PCode :=
  let len := (encodeProg prog).length
  let ro := qRom cfg prog
  .forN prog.length [] (.op2 .lt (pv "q_pc") (pv "q_end")) (fun _ => [])
    (fun j => iterPC cfg len ro nb (absAt prog j) (prog.getD j .neg)) .lineSp

/-- **The loop, decorations dropped.** -/
theorem qLoopPC_toACode (cfg : QCfg) (prog : List QInstr) (nb : NK → List PCode) :
    (qLoopPC cfg prog nb).toACode =
      .forN prog.length [] (.op2 .lt (av "q_pc") (av "q_end")) (fun _ => [])
        (fun j => toACodeL (iterPC cfg (encodeProg prog).length (qRom cfg prog) nb (absAt prog j)
          (prog.getD j .neg))) := rfl

end Midfall.Ir.Qvm
