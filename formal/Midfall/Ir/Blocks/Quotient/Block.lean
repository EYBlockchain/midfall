import Midfall.Ir.Blocks.Quotient.Dispatch
import Midfall.Ir.Blocks.VkLoad
import Midfall.Ir.Blocks.Comments.Quotient

/-!
# Midfall.Ir.Blocks.Quotient.Block: the interpreter block

## Purpose
What stands around the interpreter's loop: the registers before it, the two guards after it, and
the block the theorems are about (`qBlockPC`): the key's check and load (`vkKeyPC` of
`Blocks/VkLoad.lean`), the registers, the loop, the guards. Layer 2 (`Ir`) of SPEC §5.3.

The comment lines it prints are data, in `Midfall.Ir.Blocks.Comments.Quotient`; the code
refers to them by name.

## Main definitions
* `qRegsPC`: `y`, the pointers to the constants and the program, the main accumulator set to 0.
* `qVmRegsPC`: the five registers of the machine (`q_pc`, `q_end`, `q_sp`, `q_top`, `q_has_top`).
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
171–187 and 341–342 (`Comments.Quotient.loop`), 1187–1192 (`qEpiloguePC`); deployed contract lines
1412–1439, 1565–1587, 1588–1607, 2481–2486.
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm

section
variable (cfg : QCfg) (len : Nat)

/-- **The first registers**: `y`, the addresses of the constant table and of the program, and the
    main accumulator set to 0. -/
def qRegsPC : List PCode :=
  [.pre Comments.Quotient.compact
     (.letE "y" (.load (pn "Y_MPTR" (cfg.dataAddr len + 32 * cfg.yIdx)) .data cfg.yIdx)),
   .pre Comments.Quotient.constPtr
     (.letE "q_const_mptr" (ph cfg.constAddr)),
   .pre Comments.Quotient.programPtr
     (.letE "q_program_mptr" (ph cfg.progAddr)),
   .pre Comments.Quotient.numerator
     (.store (ph (cfg.numerAddr len)) .numer 0 (pd 0))]

/-- **The machine's registers**: the cursor at the first instruction, its end, the stack pointer at
    the stack's base, no live top. -/
def qVmRegsPC : List PCode :=
  [.pre Comments.Quotient.vmRegs
     (.letE "q_pc" (pv "q_program_mptr")),
   .pre Comments.Quotient.qEnd
     (.letE "q_end" (padd (pv "q_program_mptr") (ph len))),
   .pre Comments.Quotient.qSp (.letE "q_sp" (ph (cfg.stackAddr len))),
   .pre Comments.Quotient.qTop (.letE "q_top" (pd 0)),
   .pre Comments.Quotient.qHasTop (.letE "q_has_top" (pd 0))]

/-- **The guards after the loop**: the cursor is exactly at the end, no top is live. -/
def qEpiloguePC : List PCode :=
  [.pre Comments.Quotient.epilogue
     (.ifNZ (.op1 .iszero (.op2 .eq (pv "q_pc") (pv "q_end"))) [.revert0] true),
   .ifNZ (pv "q_has_top") [.revert0] true]

/-- The first registers, decorations dropped. -/
theorem qRegsPC_toACode : toACodeL (qRegsPC cfg len) =
    [.letE "y" (.load (al (cfg.dataAddr len + 32 * cfg.yIdx)) .data cfg.yIdx),
     .letE "q_const_mptr" (al cfg.constAddr), .letE "q_program_mptr" (al cfg.progAddr),
     .store (al (cfg.numerAddr len)) .numer 0 (al 0)] := rfl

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
    [.pre Comments.Quotient.loop (qLoopPC cfg prog nb)] ++ qEpiloguePC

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
