import Harness

/-!
# AccumulatorPieces: the public accumulator and the final pairings

## Purpose
The pieces of the deployed contract at lines 526–809 (`ec_pairing`, the accumulator's helpers, the
first two variables) and 3412–3488 (the accumulator's batching and the final pairing): printed from
the builders, compared, and checked.

## Main definitions
* `nightfallAcc`, `nightfallPairing`: the plans of the deployed contract.
* `accHelperPieces`, `finalPairingPieces`: the pieces as functions of the plan and of the first
  line, so that another output of the generator can be compared with the same code.
* `accumulatorPieces`, `accumulatorChecks`: the comparisons and the check runs of this part.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `Harness`. The runs of the point-and-scalar encoding are on this contract's memory map: they
show that the check accepts the code, not that the deployed contract has it.

## References
`test/nightfall/README.md`; `Midfall.Ir.Blocks.Accumulator`, `Midfall.Ir.Blocks.Pairing`.
-/
set_option autoImplicit false

namespace Midfall.Nightfall
open Midfall.Ir Midfall.Gen

/-! ### The plans -/

/-- **The deployed contract's accumulator.** V l.n is line n of the verifier. The encoding is read
    off the text: no flag word (V l.556) and implicit scalars (V l.735–737). -/
def nightfallAcc (d : Deployed) : AccPlan where
  kind := .pointPair             -- V l.556, l.735
  offset := d.word 8             -- header word 8; `0x0160 = 32 · 11` at V l.722
  limbs := d.word 9              -- header word 9; printed at V l.711
  limbBits := d.word 10          -- header word 10; printed at V l.710
  fixedBases := []               -- V l.755
  scratchPtr := 0xa1e0           -- V l.733
  invMptr := selMptr             -- V l.160
  instanceCptr := 0x1ee4         -- V l.59
  vkMptr := vkMptr               -- V l.71
  challengeMptr := challengeMptr -- V l.88
  thetaMptr := 0x69a0            -- V l.94

/-- **The deployed contract's final pairing.** -/
def nightfallPairing : PairingPlan where
  lowMptr := 0x80                -- V l.62
  framePtr := 0x0300             -- V l.538
  batchPtr := 0x0100             -- V l.3427
  vkMptr := vkMptr               -- V l.71
  challengeMptr := challengeMptr -- V l.88
  thetaMptr := 0x69a0            -- V l.94

/-! ### The pieces -/

/-- The accumulator's helpers, from line `a` on. Each piece starts where the previous one ends. -/
def accHelperPieces (P : Option AccPlan) (a : Nat) : List Piece :=
  ((accHelpersPF P).foldl (fun (acc : Nat × List Piece) f =>
    let p := piece f.name acc.1 0 12 f.toCst
    let last := acc.1 + (p.text.splitOn "\n").length - 1
    (last + 1, { p with last } :: acc.2)) (a, [])).2.reverse

/-- The final pairing from line `a` on, `b` its last line. -/
def finalPairingPieces (P : PairingPlan) (hasAcc : Bool) (a b : Nat) : List Piece :=
  [piece (if hasAcc then "accumulator batching and final pairing" else "final pairing") a b 12
     (toCstL (finalPairingPC P hasAcc 0)),
   piece "gap before the return" (b + 1) (b + 3) 12 (returnGap.map .trivia)]

/-- The comparisons of this part. The last lines of the helpers are computed, so the piece after
    them, at a fixed line, shows that they add up. -/
def accumulatorPieces (d : Deployed) : Except String (List Piece) :=
  return [piece "ec_pairing" 526 548 12 (ecPairingPF nightfallPairing 0 0 0).toCst] ++
    accHelperPieces (some (nightfallAcc d)) 549 ++
    [piece "r and success" 802 806 12 (toCstL rAndSuccessPC),
     piece "gap before the key section" 807 809 12 (keyGap.map .trivia)] ++
    finalPairingPieces nightfallPairing true 3412 3485

/-! ### The check runs -/

/-- **The state in which the main block starts** (`Midfall.Ir.Layout.entryD`, for the deployed
    layout, whose window `[0x80, 0x80)` is empty): the key's address and the selector are in scope,
    nothing is known, and every slot is meaningful but those of the key, which is not loaded.
    "Meaningful" says that no other region has been written over the slot, not that the code has
    written it. -/
def entryStart (d : Deployed) : SState :=
  { segStart with
    ns := ["vk", "shell_selector"], K := [], D := (nightfallLayout d).entryD 0x80 0x80 }

/-- The same, but neither the scratch nor the words of `data` are meaningful. A run from here shows
    more: the code reads no such word that it has not written. -/
def strictStart (d : Deployed) : SState :=
  { entryStart d with
    D := ((entryStart d).D.kill nightfallMap.low nightfallMap.vk).kill nightfallMap.dataBase
      nightfallMap.top }

/-- **The start of the main block** from `S`: the first two variables, the key's load (V l.827–843;
    the code hash is at V l.46) and the accumulator's early check, with the instance for the plan
    `Q` and the helpers for the plan `P` (the same, but in a control). What the main block has
    between them, the header and calldata checks, writes no memory. -/
def precheckRun (tag : String) (S : SState) (P Q : AccPlan) (accept : Bool) : CheckRun :=
  { tag, fns := (accHelpersPF (some P)).map PFn.sig, start := S,
    code := rAndSuccessPC ++
      [.block (vkKeyPC vkMptr (payloadLen / 32)
        0x98837efbcb6b372f0ad6438d4e79e34690ac1df7d6b3df9f7c6ebf41ac8fda76)] ++
      accPrecheckPC (accValidateI Q 0),
    accept }

/-- The final pairing and the return (to `RETURN_MPTR`, V l.63), from a clean state in which `data`
    is meaningful. -/
def pairingRun (tag : String) (P : PairingPlan) (hasAcc accept : Bool) : CheckRun :=
  { tag, fns := [(ecPairingPF P 0 0 0).sig], start := segStart,
    code := finalPairingPC P hasAcc 0 ++ finalPC 0x80, accept }

/-- The check runs of this part: the deployed contract's two sections, their other variants, the
    two limits of the check that `Midfall.Ir.Blocks.Accumulator` states, and the controls. -/
def accumulatorChecks (d : Deployed) : Except String (List CheckRun) :=
  let P := nightfallAcc d
  -- the recursion example's offset is 4 (`corpus/pin-outputs/ivc-decider`, l.741)
  let A := { P with kind := .pointAndScalar, offset := 4 }
  let T := { A with fixedBases := [(vkMptr + 32 * 16, true), (vkMptr + 32 * 24, false)] }
  return [
    precheckRun "early check, point pair, from the entry state" (entryStart d) P P true,
    precheckRun "early check, point pair, no word of data or scratch meaningful"
      (strictStart d) P P true,
    precheckRun "early check, point and scalar, from the entry state" (entryStart d) A A true,
    pairingRun "batching, final pairing, return" nightfallPairing true true,
    pairingRun "final pairing, return, without an accumulator" nightfallPairing false true,
    precheckRun "limit: point and scalar, no word of data or scratch meaningful"
      (strictStart d) A A false,
    precheckRun "limit: point and scalar with a tail of two scalars" (entryStart d) T T false,
    precheckRun "early check, scratch annotated one word off" (entryStart d) P
      { P with invMptr := P.invMptr - 32 } false,
    precheckRun "early check, helpers of the other encoding" (entryStart d) A P false,
    pairingRun "batching, frames annotated one word off"
      { nightfallPairing with lowMptr := nightfallPairing.lowMptr + 32 } true false]

end Midfall.Nightfall
