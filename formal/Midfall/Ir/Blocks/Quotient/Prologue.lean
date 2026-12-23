import Midfall.Ir.Blocks.Quotient.Emit
import Midfall.Ir.Blocks.Quotient.Block
import Midfall.Ir.Blocks.Comments.Quotient

/-!
# Midfall.Ir.Blocks.Quotient.Prologue: the quotient block before the interpreter

## Purpose
The quotient block (`{ let y := … … pop(y) }` in the main assembly block) starts with registers,
loops that prepare memory, and identities computed inline; the interpreter follows. This file
writes the two preparing loops and puts the comments before the block, before the loops and
before the inline identities; the registers are `qRegsPC` (`Quotient/Block.lean`), the inline
identities are generated elsewhere and are a parameter here. `Quotient/Tail.lean` has the end of
the block and the block itself. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `qBucketsPC`: the loop that sets the selector buckets to 0.
* `qPowersPC`: the table of the powers of `y`.
* `qProloguePC`: **the prologue**, from `let y` to the comment before the inline identities.

The comment lines are data, in `Midfall.Ir.Blocks.Comments.Quotient` (the comment before the
quotient's helper functions, `Comments.Quotient.helpers`, and the one before the block,
`Comments.Quotient.banner`, among them).

## Slots
| Slot | Use |
| --- | --- |
| `data[yIdx]` (`Y_MPTR`) | read into `y` |
| `numer[0]` | set to 0: the main accumulator |
| `sel[0 … nsel-1]` | set to 0: one accumulator per simple selector |
| `spow[1 … npow-1]` | `spow[i] = y^i`; `spow[0]` is neither written nor read |

## Emitted Yul

    for { let q_sel_zero_off := 0 } lt(q_sel_zero_off, 0x0140) { … } {
        mstore(add(SELECTOR_ACC_MPTR, q_sel_zero_off), 0)
    }
    {
        let q_y_power := 1
        for { let q_y_power_i := 1 } lt(q_y_power_i, 49) { … } {
            q_y_power := mulmod(q_y_power, y, r)
            mstore(add(0xa360, shl(5, q_y_power_i)), q_y_power)
        }
    }

## Loop invariants
* Buckets: before iteration `j`, `sel[i] = 0` for `i < j`, and `q_sel_zero_off = 32·j`.
* Powers: before the iteration for index `i`, `q_y_power = y^(i-1)` and `spow[k] = y^k` for
  `1 ≤ k < i`.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
`QCfg.nsel` is the number of simple selectors and `QCfg.npow` is Rust's `selector_max_power + 1`, or
at most 1 when no power is needed.

## Not covered
* The trace render (template lines 108–111).
* The direct mode without a program (template lines 1229–1273): no pinned output has it.

## References
Template `QuotientNumeratorBlock.yul` lines 1–147; `QuotientHelpers.yul`. Rust
`src/lowering/render/models.rs:634-657` (`QuotientProgram`). Deployed lines 1314–1319, 1336–1465.
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm

section
variable (cfg : QCfg) (len : Nat)

/-- `SELECTOR_ACC_MPTR`, by name. -/
def selPE : PExpr := pn "SELECTOR_ACC_MPTR" (cfg.selAddr len)

/-- **The selector buckets start at 0** (template lines 112–119; deployed lines 1440–1446); nothing
    for a circuit without simple selectors. -/
def qBucketsPC : List PCode :=
  if cfg.nsel = 0 then [] else
  let off := pv "q_sel_zero_off"
  [.pre Comments.Quotient.buckets
    (.forN cfg.nsel [.letE "q_sel_zero_off" (pd 0)] (.op2 .lt off (ph (32 * cfg.nsel)))
      (fun _ => [.assign "q_sel_zero_off" (padd off (ph 0x20))])
      (fun j => [.pre Comments.Quotient.bucketZero
        (.store (padd (selPE cfg len) off) .sel j (pd 0))]) .line)]

/-- **The table of the powers of `y`** (template lines 121–137; deployed lines 1447–1461); nothing
    when the program asks for no power, or there is no simple selector. Iteration `t` treats
    index `t + 1`. -/
def qPowersPC : List PCode :=
  if cfg.nsel = 0 ∨ cfg.npow ≤ 1 then [] else
  let i := pv "q_y_power_i"
  let pw := pv "q_y_power"
  [.pre Comments.Quotient.powers
    (.block
      [.pre Comments.Quotient.powerInit (.letE "q_y_power" (pd 1)),
       .pre Comments.Quotient.powerStart
         (.forN (cfg.npow - 1) [.letE "q_y_power_i" (pd 1)] (.op2 .lt i (pd cfg.npow))
           (fun _ => [.assign "q_y_power_i" (padd i (pd 1))])
           (fun t =>
             [.pre Comments.Quotient.powerStep
                (.assign "q_y_power" (pmulmod pw (pv "y") (pv "r"))),
              .pre Comments.Quotient.powerStore
                (.store (padd (ph (cfg.spowAddr len)) (.op2 .shl (pd 5) i)) .spow (t + 1) pw)])
           .line)])]

/-- **The prologue**: the first registers, the buckets, the powers, then the inline identities
    `inline` and the machine's registers, after the comment on the inline identities (template lines
    80–170). -/
def qProloguePC (inline : List PCode) : List PCode :=
  qRegsPC cfg len ++ qBucketsPC cfg len ++ qPowersPC cfg len ++
    prePC Comments.Quotient.inline (inline ++ qVmRegsPC cfg len)

end

end Midfall.Ir.Qvm
