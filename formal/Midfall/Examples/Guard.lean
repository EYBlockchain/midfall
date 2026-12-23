import Midfall.Ir.Check
import Midfall.Spec.Shell

/-!
# Midfall.Examples.Guard: the layout guard is checked code

## Purpose
Regression example for PLAN §3 decision 40. The `raised` layout puts the low regions at `0x1000`
and starts the main block with a guard that reverts unless the free-memory pointer is at or below
that base (SPEC §12.1):

```yul
if gt(mload(0x40), 0x1000) { revert(0, 0) }
```

Decision 40 makes this guard the first statement of the checked code (`Artifacts.code`), not a
statement in front of it. For that the layout has a one-word region for the free-memory pointer at
`0x40`, and the check must accept the guard from the entry state of decision 38, "every slot
meaningful except those that touch the window `[0x80, 0x1000)`". This file checks the three facts
that make the arrangement work, on a layout with that one region. Layer: examples (SPEC §3).

## Main definitions
* `guardLayout`: a layout whose only region is `fmp`, the word at `0x40`.
* `guardCtx`: that layout, no helper.
* `guardCode`: the guard as annotated code; the `mload` names the slot `fmp[0]`.

## Main statements
* `guard_accepted`: the check accepts the guard from the shell's entry scope with the meaningful
  slots `DSet.all.kill 0x80 0x1000`.
* `guard_rejected_of_kill_fmp`: it rejects the guard when the killed bytes also cover the pointer
  word (`DSet.all.kill 0x40 0x1000`): the read of `fmp[0]` needs the slot to be meaningful.
* `guard_erase`: the guard's erasure is the statement file's guard for `raised`,
  `Midfall.Spec.Shell.guard .raised`.

## Proof strategy
The first two are closed computations of the check (`decide +kernel`); the third unfolds the
erasure and the statement file's definition.

## Assumptions
None.

## References
SPEC §9.1 (departures from the Rust layout), §12.1 ("The guard is checked code"); PLAN §3
decisions 33, 38, 39, 40. The guard is a departure: the Rust generator at the pin has none. Its
Yul is `Midfall.Spec.Shell.guard`.
-/

set_option autoImplicit false

namespace Midfall.Examples
open YulSemantics Midfall.Ir

/-- **A layout with one named region**: `fmp`, the free-memory pointer word at `0x40`. Every other
    name has the empty region at `0`. -/
def guardLayout : Layout where
  region r := if r = .fmp then ⟨0x40, 1⟩ else ⟨0, 0⟩
  bounded r := by by_cases h : r = .fmp <;> simp [h]

/-- The context of the guard: `guardLayout`, no helper. -/
def guardCtx : Ctx := ⟨guardLayout, []⟩

/-- **The guard of the raised layout as checked code**: if the word at `0x40` (`fmp[0]`) is greater
    than `0x1000`, revert with no data. -/
def guardCode : List ACode :=
  [.ifNZ (.op2 .gt (.load (.lit 0x40) .fmp 0) (.lit 0x1000)) [.revert0]]

/-- **The check accepts the guard from the killing entry state**: from the shell's entry scope
    (`vk`, `shell_selector`), no known value, clean, no flag, and every slot meaningful except
    those that touch `[0x80, 0x1000)` (PLAN §3 decision 38), the check of `guardCode` succeeds.
    The pointer word `[0x40, 0x60)` is outside the killed window, so its read is allowed. -/
theorem guard_accepted :
    (checkL guardCtx none
        { ns := ["vk", "shell_selector"], K := [], D := DSet.all.kill 0x80 0x1000, clean := true,
          flags := [] } 0
      guardCode).toOption.isSome = true := by
  decide +kernel

/-- **The check rejects the guard if the pointer word is killed too**: from the same entry state
    but with `[0x40, 0x1000)` killed, the read of `fmp[0]` is of a slot that is not meaningful, and
    the check fails. This shows that the acceptance above depends on the window starting at
    `0x80`. -/
theorem guard_rejected_of_kill_fmp :
    (checkL guardCtx none
        { ns := ["vk", "shell_selector"], K := [], D := DSet.all.kill 0x40 0x1000, clean := true,
          flags := [] } 0
      guardCode).toOption.isSome = false := by
  decide +kernel

/-- **The guard's erasure is the statement file's guard**: `emitL` of `guardCode` is
    `Midfall.Spec.Shell.guard .raised`, `if gt(mload(0x40), 0x1000) { revert(0, 0) }`. -/
theorem guard_erase : emitL guardCode = Midfall.Spec.Shell.guard .raised := by
  simp [guardCode, emitL, ACode.emit, AExpr.toYul, Op2.yul, Midfall.Spec.Shell.guard, revertYul,
    Midfall.Spec.lowBase]

end Midfall.Examples
