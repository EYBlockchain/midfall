import Midfall.Ir.Blocks.Opening.Plan
import Midfall.Ir.Blocks.Transcript.Segment
import Midfall.Ir.Blocks.Comments.Opening

/-!
# Midfall.Ir.Blocks.Opening.Rotations: the rotation points and the powers of `x1`

## Purpose
The first two sub-blocks of the multi-open section: the points `x · ω^k` at which commitments are
opened, and the powers of the challenge `x1` that batch the commitments of a point set. Each is
written once, as decorated code (`PCode`) that is printed and checked, for every opening schedule.
Layer 2 (`Ir`) of SPEC §5.3.

The comment lines it prints are data, in `Midfall.Ir.Blocks.Comments.Opening`; the code
refers to them by name.

## Main definitions
* `rotationsPC S`: sub-block 1. `stepRot`, `storeRot`: one step of the walk, one store.
* `x1PowersPC S`: sub-block 2.

For the rotations `[-2, 0, 1]`, `rotationsPC` prints

```
// 3 distinct rotation(s)
let x := mload(X_MPTR)
let omega := mload(OMEGA_MPTR)
let omega_inv := mload(OMEGA_INV_MPTR)
let x_pow_of_omega := x
mstore(add(ROT_POINTS_MPTR, 0x20), x_pow_of_omega)
x_pow_of_omega := mulmod(x_pow_of_omega, omega, r)
mstore(add(ROT_POINTS_MPTR, 0x40), x_pow_of_omega)
x_pow_of_omega := x
x_pow_of_omega := mulmod(x_pow_of_omega, omega_inv, r)
x_pow_of_omega := mulmod(x_pow_of_omega, omega_inv, r)
mstore(add(ROT_POINTS_MPTR, 0x0), x_pow_of_omega)
```

In words: word `k` of the window is `x · ω^(rot_k)`, where `rot_k` is the `k`-th distinct rotation
in increasing order. The walk visits every rotation between the smallest and the largest, one
multiplication per step, and stores those that are needed.

For five powers, `x1PowersPC` prints (truncated form)

```
// pre-compute 5 x1 power(s)
let x1 := mload(X1_MPTR)
mstore(X1_POWERS_MPTR, 1)
let acc := 1
let p := X1_POWERS_MPTR
for { let i := 0 } lt(i, 0x4) { i := add(i, 1) } {
    p := add(p, 0x20)
    acc := mulmod(acc, x1, r)
    mstore(p, and(acc, 0xffffffffffffffffffffffffffffffff))
}
```

In words: word `i` of the window is `x1^i mod r`, or its low 128 bits when `S.truncated`; the
product `acc` keeps all its bits. Loop invariant: before iteration `i`, `acc = x1^i mod r`, `p` is
the address of word `i`, and words `0 … i` are written.

| Slot | Use | Meaning |
| --- | --- | --- |
| `data` at `X_MPTR`, `X1_MPTR` | read | the challenges `x`, `x1` |
| `vk[4]`, `vk[5]` | read | `ω`, `ω⁻¹` |
| `data` from `ROT_POINTS_MPTR` | written, one word per distinct rotation | the rotation points |
| `data` from `X1_POWERS_MPTR` | written, `x1Count` words | the powers of `x1` |

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
The trace lines of sub-block 1 (`trace`, `mod.rs:908-937`): the first version of the certified
generator excludes the trace option (`docs/generator-inventory.md` §10).

## References
Rust `proofs/solidity-verifier/src/lowering/kzg/mod.rs:858-940` ("Block 1"), `:947-994`
("Block 2"); deployed contract lines 2796–2836. SPEC §8.
-/
set_option autoImplicit false

namespace Midfall.Ir

namespace OpeningSchedule

variable (S : OpeningSchedule)

/-- `mstore(add(ROT_POINTS_MPTR, 32 k), x_pow_of_omega)` if `r` is the `k`-th distinct rotation,
    nothing if it is not one (`store_rot`, `mod.rs:874-881`). -/
def storeRot (r : Int) : List PCode :=
  match S.rotIx r with
  | some k => [S.winSt .rotPoints k (pv "x_pow_of_omega")]
  | none => []

/-- One step of the walk, `x_pow_of_omega := mulmod(x_pow_of_omega, w, r)`, and the store at the
    rotation `r` it arrives at (`mod.rs:891-894`, `:901-904`). -/
def stepRot (w : String) (r : Int) : List PCode :=
  .assign "x_pow_of_omega" (pmulmod (pv "x_pow_of_omega") (pv w) (pv "r")) :: S.storeRot r

/-- **Sub-block 1**: the rotation points. From `x` forward to the largest rotation with `omega`,
    then from `x` back to the smallest with `omega_inv` (`mod.rs:858-906`). -/
def rotationsPC : List PCode :=
  let top := (S.distinctRots.foldl max 0).toNat
  let low := (S.distinctRots.foldl min 0).natAbs
  [.pre (Comments.Opening.rotations S.distinctRots.length) (.letE "x" (S.ld .x)),
   .letE "omega" (.load (S.keyAdr "OMEGA_MPTR" 4) .vk 4),
   .letE "omega_inv" (.load (S.keyAdr "OMEGA_INV_MPTR" 5) .vk 5),
   .letE "x_pow_of_omega" (pv "x")] ++ S.storeRot 0 ++
  ((List.range top).flatMap fun (k : Nat) => S.stepRot "omega" (k + 1)) ++
  if low = 0 then [] else
    .assign "x_pow_of_omega" (pv "x") ::
      (List.range low).flatMap fun (k : Nat) => S.stepRot "omega_inv" (-(k + 1))

/-- **Sub-block 2**: the powers of `x1`, `x1^0 = 1` stored apart and the others in a loop
    (`mod.rs:947-994`). With one power there is no loop. -/
def x1PowersPC : List PCode :=
  let n := S.x1Count
  [.pre (Comments.Opening.x1Powers n) (.letE "x1" (S.ld .x1)),
   .store (S.adr .x1Powers) .data (S.ix .x1Powers) (pd 1)] ++
  if n ≤ 1 then [] else
    [.letE "acc" (pd 1),
     .letE "p" (S.adr .x1Powers),
     .forN (n - 1) [.letE "i" (pd 0)] (.op2 .lt (pv "i") (pm (n - 1)))
       (fun _ => [.assign "i" (padd (pv "i") (pd 1))])
       (fun i => [.assign "p" (padd (pv "p") (pm 32)),
         .assign "acc" (pmulmod (pv "acc") (pv "x1") (pv "r")),
         .store (pv "p") .data (S.ix .x1Powers + (i + 1))
           (if S.truncated then .op2 .and (pv "acc") (pm mask128) else pv "acc")])
       .line]

end OpeningSchedule

end Midfall.Ir
