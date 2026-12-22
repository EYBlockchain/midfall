import Midfall.Ir.PCode
import Midfall.Ir.Qvm.Instr

/-!
# Midfall.Ir.Blocks.Quotient.Layout: the interpreter's memory and its annotations

## Purpose
The memory layout of the quotient interpreter for one program (`qLayout`: six regions, one after
the other, as `QCfg` describes them), its read-only region (`qRom`: the key's payload, in which the
program and the constant table live), and the three annotations the builders of this directory
write: the payload's word at a program byte, a constant's value, a data pointer's word. Layer 2
(`Ir`) of SPEC §5.3.

| Region | Content | Written by |
| --- | --- | --- |
| `vk` | the key's payload (read-only) | the key load, once |
| `data` | the words the program reads; `y` is one of them | the code before the interpreter |
| `sel` | one accumulator per simple selector | `fold_selector`, the native bodies |
| `numer` | the main accumulator (one word) | the registers' code, `fold_selector`, native bodies |
| `spow` | the powers of `y` for `sel`; word 0 is never used | the code before the interpreter |
| `stack` | the spilled operands; scratch of the native bodies | the pushes, the native bodies |

## Main definitions
* `qRegion`, `qRom`, `qLayout`: the layout.
* `wAt`, `cAt`, `dIdx`: the annotations.

## Main statements
* `qRom_name`, `qRom_var`, `qRom_bytes`: the parts of the read-only region.
* `wAt_eq`: the word annotation is the semantics' word of the payload's byte list.

## Proof strategy
Every region ends before the layout's end (`bounded`): linear arithmetic, region by region.

## Assumptions
None. The annotations carry no trust: the check verifies each against the payload or the known
variables.

## References
SPEC §7.1 (the read-only region), §5.2 (regions); PLAN §3 decision 47. The deployed addresses are
in `test/qvm/README.md`.
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm
open YulSemantics YulSemantics.EVM

/-- The six regions, in order from `cfg.base`, for a program of `len` bytes. -/
def qRegion (cfg : QCfg) (len : Nat) (r : RegionName) : Region :=
  if r = "vk" then ⟨cfg.base, cfg.nrom len⟩
  else if r = "data" then ⟨cfg.dataAddr len, cfg.ndata⟩
  else if r = "spow" then ⟨cfg.spowAddr len, cfg.npow⟩
  else if r = "sel" then ⟨cfg.selAddr len, cfg.nsel⟩
  else if r = "numer" then ⟨cfg.numerAddr len, 1⟩
  else if r = "stack" then ⟨cfg.stackAddr len, cfg.nstack⟩
  else ⟨0, 0⟩

/-- **The read-only region**: the payload of a program, loaded from the code at the address the
    variable `vk` holds. -/
def qRom (cfg : QCfg) (prog : List QInstr) : Rom := ⟨"vk", "vk", (cfg.romBytes prog).toArray⟩

/-- **The layout** of the interpreter for `prog`. When the configuration does not fit below `2^32`
    every region is empty (`Qvm.wf` excludes this case; it only makes `bounded` provable). The
    program's length is computed once, outside `region`, which the check calls at every access. -/
def qLayout (cfg : QCfg) (prog : List QInstr) : Layout :=
  let len := (encodeProg prog).length
  let fits := decide (cfg.endAddr len < 2 ^ 32)
  { region := fun r => if fits then qRegion cfg len r else ⟨0, 0⟩
    bounded := by
      intro r
      split
      · rename_i h
        have h : cfg.endAddr len < 2 ^ 32 := of_decide_eq_true h
        simp only [qRegion, QCfg.endAddr, QCfg.stackAddr, QCfg.numerAddr,
          QCfg.selAddr, QCfg.spowAddr, QCfg.dataAddr] at h ⊢
        repeat' split
        all_goals (simp only; omega)
      · decide
    rom := some (qRom cfg prog) }

/-- The name of the read-only region. The proofs rewrite with this and the next two, so that the
    payload itself stays folded. -/
theorem qRom_name (cfg : QCfg) (prog : List QInstr) : (qRom cfg prog).name = "vk" := rfl

/-- The variable that holds the key contract's address. -/
theorem qRom_var (cfg : QCfg) (prog : List QInstr) : (qRom cfg prog).var = "vk" := rfl

/-- The payload as a list is the configuration's bytes. -/
theorem qRom_bytes (cfg : QCfg) (prog : List QInstr) :
    (qRom cfg prog).bytes = cfg.romBytes prog := rfl

/-! ### Annotations -/

section
variable (cfg : QCfg) (len : Nat) (ro : Rom)

/-- The word annotation of a full-word read of program byte `k`: the payload's word there. -/
def wAt (k : Nat) : Nat := (ro.wordAt (32 * cfg.pre.length + k)).toNat

/-- The constant number `c`, as an annotation. -/
def cAt (c : Nat) : Nat := (cfg.const c).toNat

/-- The data word a pointer `p` points to. -/
def dIdx (p : Nat) : Nat := (p - cfg.dataAddr len) / 32

end

/-- The word annotation of the interpreter's payload, read off its byte list (how the proofs of
    `Midfall.Proofs.Coverage.Blocks.Quotient` compute it). -/
theorem wAt_eq (cfg : QCfg) (prog : List QInstr) (k : Nat) :
    wAt cfg (qRom cfg prog) k =
      (wordFrom (cfg.romBytes prog) (32 * cfg.pre.length + k)).toNat := by
  rw [wAt, Rom.wordAt_eq, qRom_bytes]

end Midfall.Ir.Qvm
