import Midfall.Ir.Blocks.Quotient.Dispatch
import Midfall.Ir.Blocks.VkLoad

/-!
# Midfall.Ir.Blocks.Quotient.Block: the interpreter block

## Purpose
What stands around the interpreter's loop: the registers before it, the two guards after it, and
the block the theorems are about (`qBlockPC`): the key's check and load (`vkKeyPC` of
`Blocks/VkLoad.lean`), the registers, the loop, the guards. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `qRegsPC`: `y`, the pointers to the constants and the program, the main accumulator set to 0.
* `qVmRegsPC`: the five registers of the machine (`q_pc`, `q_end`, `q_sp`, `q_top`, `q_has_top`).
* `qLoopTrivia`: the comment lines before the loop.
* `qEpiloguePC`: the two guards.
* `qBlockPC`: the block.

`qRegsPC` and `qVmRegsPC` are two values because the deployed text has other code between them,
which this file does not write: the loop that zeroes the selector buckets, the loop that fills
the power table (template lines 113–136) and the identities computed inline (140–147). The
theorems take their effect as a hypothesis on the start state (`QPre`): the buckets and the powers
are meaningful.

| Slot | Use |
| --- | --- |
| `vk[0 …]` | written by the key load |
| `data[yIdx]` (`Y_MPTR`) | read into `y` |
| `numer[0]` | set to 0 |

## Main statements
* `qRegsPC_toACode`, `qVmRegsPC_toACode`, `qEpiloguePC_toACode`: the pieces, decorations dropped
  (`rfl`).
* `qBlock_eq`: the block as what is before the loop, the loop, the guards.

## Proof strategy
`rfl`; the block is split with `toACodeL_append`.

## Assumptions
None.

## References
SPEC §7.1; template `QuotientNumeratorBlock.yul` lines 80–107 (`qRegsPC`), 148–170 (`qVmRegsPC`),
171–187 and 341–342 (`qLoopTrivia`), 1187–1192 (`qEpiloguePC`); deployed contract lines
1412–1439, 1565–1587, 1588–1607, 2481–2486.
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm

section
variable (cfg : QCfg) (len : Nat)

/-- **The first registers**: `y`, the addresses of the constant table and of the program, and the
    main accumulator set to 0. -/
def qRegsPC : List PCode :=
  [.pre [c' "Compact quotient-program mode.",
         c' "",
         c' "The largest identity expressions are not all emitted as",
         c' "unrolled Yul. Instead, most arithmetic is encoded as a small",
         c' "q_program bytecode stored in the VK payload. This block",
         c' "interprets that program, while selected heavy identities may",
         c' "still be emitted as native callbacks for gas.",
         c' "",
         c' "Compact mode is a code-size trade: short bytecode operands",
         c' "name already-planned memory slots, and the interpreter turns",
         c' "those names into Fr arithmetic. The opcode stream is fully",
         c' "generated and pinned by the VK/runtime codehash; no proof",
         c' "calldata can alter control flow.",
         c' "Load the quotient batching challenge used by every fold."]
     (.letE "y" (.load (pn "Y_MPTR" (cfg.dataAddr len + 32 * cfg.yIdx)) "data" cfg.yIdx)),
   .pre [.blank,
         c' "q_const_mptr points to Fr constants used by the VM.",
         c' "q_program_mptr points to the bytecode stream.",
         c' "Constants are stored as consecutive 32-byte Fr words."]
     (.letE "q_const_mptr" (ph cfg.constAddr)),
   .pre [c' "Program bytes are also stored in the VK payload, packed into",
         c' "32-byte words by PackedProgramCodec."]
     (.letE "q_program_mptr" (ph cfg.progAddr)),
   .pre [c' "Running Horner accumulator for fully evaluated identities.",
         c' "After all identities, this is nu_y(x) for the `None`",
         c' "identity group.",
         c' "Initialize A = 0 before scanning the identity stream."]
     (.store (ph (cfg.numerAddr len)) "numer" 0 (pd 0))]

/-- **The machine's registers**: the cursor at the first instruction, its end, the stack pointer at
    the stack's base, no live top. -/
def qVmRegsPC : List PCode :=
  [.pre [.blank,
         c' "VM registers:",
         c' "  q_pc      current bytecode pointer",
         c' "  q_end     end of bytecode stream",
         c' "  q_sp      memory stack pointer for non-top stack values",
         c' "  q_top     cached top-of-stack value",
         c' "  q_has_top whether q_top currently holds a stack value",
         c' "",
         c' "The cached top reduces memory traffic in the interpreter.",
         c' "q_sp's registered range must cover the interpreted operand",
         c' "stack plus any native callback scratch that reuses this base",
         c' "pointer. In particular, the native permutation callback",
         c' "writes a structured scratch table at program.stack_mptr.",
         c' "q_pc starts at the first encoded instruction."]
     (.letE "q_pc" (pv "q_program_mptr")),
   .pre [c' "q_end is an exclusive byte pointer for the VM loop."]
     (.letE "q_end" (padd (pv "q_program_mptr") (ph len))),
   .pre [c' "q_sp starts at the first free stack word."] (.letE "q_sp" (ph (cfg.stackAddr len))),
   .pre [c' "q_top is meaningless until q_has_top is set."] (.letE "q_top" (pd 0)),
   .pre [c' "q_has_top = 0 means the VM stack is empty."] (.letE "q_has_top" (pd 0))]

/-- The comment lines before the loop. The line of 16 spaces is what the template's own comment
    (`{# … #}`, template lines 188–340) leaves behind: its indentation. -/
def qLoopTrivia : List Trivia :=
  [.blank,
   c' "q_program opcode summary:",
   c' "  0x01/0x09 push const       0x02/0x05 push memory",
   c' "  0x03/0x04 push token ptr   0x06 add, 0x07 mul, 0x08 neg",
   c' "  0x0a fold main identity    0x0b fold selector identity",
   c' "  0x0c..0x11 add/mul const or memory into top",
   c' "  0x12..0x16 fused add-mul runs",
   c' "  0x17/0x18 reserved",
   c' "  0x19 native permutation    0x1b native heavy identity",
   c' "  0x1c LIN7                 0x1d BILIN7_ROW",
   c' "  0x1e BILIN7_PAIRWISE      0x1f native lookup",
   c' "  0x20 POW5                 0x21 MODARITH7",
   c' "  0x22 AFFINE_SUM",
   c' "",
   c' "The default IVC verifier uses one physical encoding for the",
   c' "logical VM: compact byte-oriented opcodes with variable-width",
   c' "operands, dynamic runs, and limb-aware cases.",
   .spaces 16,
   c' "Byte-oriented encoding: opcodes are one byte followed by",
   c' "variable-width operand bytes."]

/-- **The guards after the loop**: the cursor is exactly at the end, no top is live. -/
def qEpiloguePC : List PCode :=
  [.pre [c' "The VK-pinned bytecode must end exactly at q_end and every",
         c' "identity must have been consumed by a fold/native callback.",
         c' "This catches malformed generator output whose final opcode",
         c' "over-reads operands or leaves a partial expression live."]
     (.ifNZ (.op1 .iszero (.op2 .eq (pv "q_pc") (pv "q_end"))) [.revert0] true),
   .ifNZ (pv "q_has_top") [.revert0] true]

/-- The first registers, decorations dropped. -/
theorem qRegsPC_toACode : toACodeL (qRegsPC cfg len) =
    [.letE "y" (.load (al (cfg.dataAddr len + 32 * cfg.yIdx)) "data" cfg.yIdx),
     .letE "q_const_mptr" (al cfg.constAddr), .letE "q_program_mptr" (al cfg.progAddr),
     .store (al (cfg.numerAddr len)) "numer" 0 (al 0)] := rfl

/-- The machine's registers, decorations dropped. -/
theorem qVmRegsPC_toACode : toACodeL (qVmRegsPC cfg len) =
    [.letE "q_pc" (av "q_program_mptr"), .letE "q_end" (aadd (av "q_program_mptr") (al len)),
     .letE "q_sp" (al (cfg.stackAddr len)), .letE "q_top" (al 0),
     .letE "q_has_top" (al 0)] := rfl

/-- The guards, decorations dropped. -/
theorem qEpiloguePC_toACode : toACodeL qEpiloguePC =
    [.ifNZ (.op1 .iszero (.op2 .eq (av "q_pc") (av "q_end"))) [.revert0],
     .ifNZ (av "q_has_top") [.revert0]] := rfl

end

/-- **The interpreter block** for the program `prog`, key hash `hash`, native bodies `nb`: the key
    check and load, the registers, the loop, the guards. -/
def qBlockPC (cfg : QCfg) (prog : List QInstr) (hash : Nat) (nb : NK → List PCode) : List PCode :=
  let len := (encodeProg prog).length
  vkKeyPC cfg.base (cfg.nrom len) hash ++ qRegsPC cfg len ++ qVmRegsPC cfg len ++
    [.pre qLoopTrivia (qLoopPC cfg prog nb)] ++ qEpiloguePC

/-- **The interpreter block as code**: what the check runs on and every theorem is about. -/
def qBlock (cfg : QCfg) (prog : List QInstr) (hash : Nat) (nb : NK → List PCode) : List ACode :=
  toACodeL (qBlockPC cfg prog hash nb)

/-- **The block in its parts**: what is before the loop, the loop, the guards. -/
theorem qBlock_eq (cfg : QCfg) (prog : List QInstr) (hash : Nat) (nb : NK → List PCode) :
    qBlock cfg prog hash nb =
      toACodeL (vkKeyPC cfg.base (cfg.nrom (encodeProg prog).length) hash ++
        qRegsPC cfg (encodeProg prog).length ++ qVmRegsPC cfg (encodeProg prog).length) ++
      ((qLoopPC cfg prog nb).toACode :: toACodeL qEpiloguePC) := by
  simp only [qBlock, qBlockPC, toACodeL_append, List.append_assoc]; rfl

end Midfall.Ir.Qvm
