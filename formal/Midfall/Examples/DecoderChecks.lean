import YulSemantics
import Midfall.Proofs.Lowering.Shell.Decoder

/-!
# Midfall.Examples.DecoderChecks: solc's nine argument checks on concrete calldata

## Purpose
`Midfall.Proofs.Lowering.DecoderOk` states the nine checks of solc's decoder for
`verifyProof(bytes, uint256[])`. This file evaluates it on calldata that passes, and on calldata
that fails each of the nine, and compares it each time with a run of the shell's decoder. Layer:
examples (SPEC §3).

## Main definitions
* `decoderRuns`: the shell's decoder, run by the interpreter, does not revert.
* `argChecks`, `firstFailure`: the nine comparisons one by one, and the first that fails.
* `agree`: the predicate and the run have the given verdict, and the first failure is the given one.

## Main statements
None (`#guard`s). The general fact is `Midfall.Proofs.Lowering.accK_decoder`.

## Proof strategy
Evaluation.

## Assumptions
None.

## Not covered
The proof that the predicate is the decoder's behaviour, for every calldata: `accK_decoder`.

## References
SPEC §12; `Midfall.Spec.Shell.abiDecodeVerifyProof`.
-/
set_option autoImplicit false

namespace Midfall.Examples
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Lowering
open Midfall.Spec

/-- The selector, then words, then `extra` zero bytes. -/
def decoderBytes (ws : List Nat) (extra : Nat := 0) : List UInt8 :=
  [0x1e, 0x8e, 0x1e, 0x13] ++ (ws.map fun n => Bytes.wordBytes (BitVec.ofNat 256 n)).flatten ++
    List.replicate extra 0

/-- The shell's decoder, run on the calldata, does not revert. -/
def decoderRuns (cd : List UInt8) : Bool :=
  match Interp.run EVM.exec 100 Shell.abiDecodeVerifyProof
      { EvmState.init with env := { EvmState.init.env with calldata := cd } } with
  | .ok (_, st, _) => st.halted.isNone
  | _ => false

/-- The four comparisons of `ArgOk`, one by one. -/
def argChecks (cd : List UInt8) (head stride : Nat) : List Bool :=
  let size := BitVec.ofNat 256 cd.length
  let pos := 4#256 + wordFrom cd head
  let len := wordFrom cd pos.toNat
  [decide ((wordFrom cd head).toNat ≤ 0xffffffffffffffff), (pos + 0x1f#256).slt size,
   decide (len.toNat ≤ 0xffffffffffffffff),
   decide ((pos + 0x20#256 + len * BitVec.ofNat 256 stride).toNat ≤ size.toNat)]

/-- The number of the first comparison that fails, from 1 to 9; `none` if all pass. -/
def firstFailure (cd : List UInt8) : Option Nat :=
  let head := !(BitVec.ofNat 256 cd.length - 4#256).slt 64#256
  ((head :: argChecks cd 4 1 ++ argChecks cd 36 32).idxOf? false).map (· + 1)

/-- `DecoderOk` and the run both pass exactly when `n` is `none`, and otherwise `n` is the first
    comparison that fails. -/
def agree (cd : List UInt8) (n : Option Nat) : Bool :=
  decide (DecoderOk ⟨cd.toArray⟩) == n.isNone && decoderRuns cd == n.isNone && firstFailure cd == n

/-- The canonical calldata of a proof of 64 bytes and two public inputs. -/
def canonical : List Nat := [0x40, 0xa0, 64, 11, 12, 2, 7, 8]

-- accepted: the canonical calldata; bytes after it; the two arguments in the other order; both
-- arguments empty and sharing their length word
#guard agree (decoderBytes canonical) none
#guard agree (decoderBytes canonical 5) none
#guard agree (decoderBytes [0xa0, 0x40, 2, 7, 8, 64, 11, 12]) none
#guard agree (decoderBytes [0x40, 0x40, 0]) none
-- 1: the two head words do not fit
#guard agree (decoderBytes [0x40] 31) (some 1)
-- 2 to 5: the proof's offset is too large; its length word is not in the calldata; its length is
-- too large; its bytes are not in the calldata
#guard agree (decoderBytes [2 ^ 64, 0xa0, 64, 11, 12, 2, 7, 8]) (some 2)
#guard agree (decoderBytes [0x100, 0xa0, 64, 11, 12, 2, 7, 8]) (some 3)
#guard agree (decoderBytes [0x40, 0xa0, 2 ^ 64, 11, 12, 2, 7, 8]) (some 4)
#guard agree (decoderBytes [0x40, 0xa0, 161, 11, 12, 2, 7, 8]) (some 5)
-- 6 to 9: the same for the public inputs
#guard agree (decoderBytes [0x40, 2 ^ 64, 64, 11, 12, 2, 7, 8]) (some 6)
#guard agree (decoderBytes [0x40, 0x100, 64, 11, 12, 2, 7, 8]) (some 7)
#guard agree (decoderBytes [0x40, 0xa0, 64, 11, 12, 2 ^ 64, 7, 8]) (some 8)
#guard agree (decoderBytes [0x40, 0xa0, 64, 11, 12, 3, 7, 8]) (some 9)
-- at the limit: the proof's bytes end with the calldata (one more is the case 5 above)
#guard agree (decoderBytes [0x40, 0xa0, 160, 11, 12, 2, 7, 8]) none

end Midfall.Examples
