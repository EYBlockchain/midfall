import Midfall.Ir.Blocks.Opening.FinalMsm

/-!
# Midfall.Ir.Blocks.Opening.PairingInputs: the two points of the final pairing

## Purpose
The last sub-block of the multi-open section: from the commitment and the value of the single
opening, the two points of the pairing check (the two sides of the Reference verifier's `DualMSM`,
`Midfall.Halo2.MultiPrepare.PhaseC.dual`). Written once, as decorated code (`PCode`) that is printed
and checked, for every opening schedule. Layer 2 (`Ir`) of SPEC §5.3.

The comment lines it prints are data, in `Midfall.Ir.Blocks.Comments.Opening`; the code
refers to them by name.

## Main definitions
* `pairingInputsPC S site`: the sub-block. It uses four precompile call sites, from `site`:
  a scalar multiplication, an addition, a scalar multiplication, an addition.
* `lowAdr`, `mulCall`, `addCall`: the address of a word of the frame, and the two kinds of call.

`pairingInputsPC` prints, for a frame at `0x80`,

```
// Scale z*pi - vG before the final pairing check
// pairing inputs (LHS = pi; RHS = final_com - v*G + x3*pi)
mcopy(PAIRING_LHS_MPTR, PI_MPTR, 0x80)
mcopy(0x80, G1_BASE_MPTR, 0x80)
mstore(0x100, addmod(0, sub(r, mload(V_MPTR)), r))
if success {
    success := staticcall(gas(), 0x0c, 0x80, 0xa0, 0x80, 0x80)
    success := and(success, eq(returndatasize(), 0x80))
}
mcopy(0x100, FINAL_COM_MPTR, 0x80)
if success { … 0x0b, 0x80, 0x100, 0x80, 0x80 … }
mcopy(0x100, PI_MPTR, 0x80)
mstore(0x180, mload(X3_MPTR))
if success { … 0x0c, 0x100, 0xa0, 0x100, 0x80 … }
if success { … 0x0b, 0x80, 0x100, 0x80, 0x80 … }
mcopy(PAIRING_RHS_MPTR, 0x80, 0x80)
```

In words: `lhs = π` and `rhs = final_com - v · G + x3 · π`, with `G` the generator in the key. The
sum is built in the frame's first point: `-v · G`, then `+ final_com`, then `+ x3 · π`, the second
point holding each term in turn.

| Slot | Use | Meaning |
| --- | --- | --- |
| `data` at `PI_MPTR`, `FINAL_COM_MPTR`, `V_MPTR`, `X3_MPTR` | read | `π`, `final_com`, `v`, `x3` |
| `vk[12 … 15]` | read | `G` |
| `pcs[0 … 8]` | written, then read by the calls | two points and a scalar |
| `data` at `PAIRING_LHS_MPTR`, `PAIRING_RHS_MPTR` | written, four words each | the two points |

If a call fails, `success` becomes 0, the later calls are not made and the stored right-hand point
is meaningless; the final pairing's guard then reverts.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
Nothing of the Rust emitter's block.

## References
Rust `proofs/solidity-verifier/src/lowering/kzg/mod.rs:1706-1770` ("Block 6"); deployed contract
lines 3381–3410. SPEC §8.
-/
set_option autoImplicit false

namespace Midfall.Ir

namespace OpeningSchedule

variable (S : OpeningSchedule)

/-- Word `i` of the frame: its address, as printed. The region `pcs` starts there too
    (`Midfall.Ir.MainMap.low`). -/
def lowAdr (i : Nat) : PExpr := pm (S.lowMptr + 32 * i)

/-- A scalar multiplication in place: the point `pcs[i … i+3]` times the scalar `pcs[i+4]`. -/
def mulCall (site i : Nat) : PCode :=
  flagCallIfPC "success" site
    { addr := 0x0c, inE := S.lowAdr i, inR := .pcs, inI := i, inW := 5,
      outE := S.lowAdr i, outR := .pcs, outI := i, outW := 4, inF := .hexMin, outF := .hexMin }

/-- The sum of the frame's two points, into the first. -/
def addCall (site : Nat) : PCode :=
  flagCallIfPC "success" site
    { addr := 0x0b, inE := S.lowAdr 0, inR := .pcs, inI := 0, inW := 8,
      outE := S.lowAdr 0, outR := .pcs, outI := 0, outW := 4, inF := .hexMin, outF := .hexMin }

/-- **The sub-block** (`mod.rs:1706-1769`). -/
def pairingInputsPC (site : Nat) : List PCode :=
  let toData (w src : OpeningWord) : PCode :=
    copyPt (S.adr w) .data (S.ix w) (S.adr src) (.data, S.ix src)
  let toFrame (i : Nat) (src : PExpr) (sl : RegionName × Nat) : PCode :=
    copyPt (S.lowAdr i) .pcs i src sl
  [.pre Comments.Opening.pairingInputs (toData .pairingLhs .pi),
   toFrame 0 (S.keyAdr "G1_BASE_MPTR" 12) (.vk, 12),
   .store (S.lowAdr 4) .pcs 4
     (.op3 .addmod (pd 0) (.op2 .sub (pv "r") (S.ld .v)) (pv "r")),
   S.mulCall site 0,
   toFrame 4 (S.adr .finalCom) (.data, S.ix .finalCom),
   S.addCall (site + 1),
   toFrame 4 (S.adr .pi) (.data, S.ix .pi),
   .store (S.lowAdr 8) .pcs 8 (S.ld .x3),
   S.mulCall (site + 2) 4,
   S.addCall (site + 3),
   copyPt (S.adr .pairingRhs) .data (S.ix .pairingRhs) (S.lowAdr 0) (.pcs, 0)]

end OpeningSchedule

end Midfall.Ir
