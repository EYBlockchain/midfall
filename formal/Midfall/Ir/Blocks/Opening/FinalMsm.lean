import Midfall.Ir.Blocks.Opening
import Midfall.Ir.Blocks.Opening.Plan
import Midfall.Ir.Blocks.Comments.Opening

/-!
# Midfall.Ir.Blocks.Opening.FinalMsm: the last multi-scalar multiplication

## Purpose
The sub-block of the multi-open section that builds the single opening: the powers of `x4`, the
value `v`, and the commitment it belongs to, computed by one call of the precompile `0x0c` over
every commitment of the key and of the proof (the Reference verifier's `finalCom` and `vCalc`,
`Midfall.Halo2.MultiPrepare`). Written once, as decorated code (`PCode`) that is printed and
checked, for every opening schedule. Layer 2 (`Ir`) of SPEC §5.3.

The comment lines it prints are data, in `Midfall.Ir.Blocks.Comments.Opening`; the code
refers to them by name.

## Main definitions
* `MsmFrame`: where the input of the multi-scalar multiplication is written; `msmFrame`: the
  schedule's.
* `scalarOf S s i`: the scalar of commitment `i` of set `s`. `pairPC`: one pair.
* `linearizedPC`: the pairs of the linearized commitment; `limbPC`, `selectorPC`: those of one limb
  and of one selector.
* `comPairsPC`, `pairsPC`: the pairs of one commitment, of a list of commitments.
* `finalMsmPC S site fr`: the sub-block. It uses one precompile call site, `site`.

For one set of three commitments (the second the identity, the third the linearized commitment with
two limbs and one selector), `finalMsmPC` prints, after the lines of `x4BlockPC`,

```
mcopy(0xa320, 0x98e0, 0x80)
mstore(0xa3a0, 1)
let lin_query_scalar_1 := mload(add(X1_POWERS_MPTR, 0x40))
let lin_cur_scalar_1 := mulmod(lin_query_scalar_1, lin_one_minus_x_n, r)
mcopy(0xa3c0, add(QUOTIENT_LIMB_COMMS_MPTR_BASE, 0x0), 0x80)
mstore(0xa440, lin_cur_scalar_1)
lin_cur_scalar_1 := mulmod(lin_cur_scalar_1, lin_x_split, r)
mcopy(0xa460, add(QUOTIENT_LIMB_COMMS_MPTR_BASE, 0x80), 0x80)
mstore(0xa4e0, lin_cur_scalar_1)
mcopy(0xa500, 0x5a20, 0x80)
mstore(0xa580, mulmod(lin_query_scalar_1, mload(add(SELECTOR_ACC_MPTR, 0x0)), r))
mcopy(0xa5a0, F_COM_MPTR, 0x80)
mstore(0xa620, x4_pow_1)
if success {
    success := staticcall(gas(), 0x0c, 0xa320, 0x320, FINAL_COM_MPTR, 0x80)
    success := and(success, eq(returndatasize(), 0x80))
}
mstore(V_MPTR, v)
```

In words: with `C_{s,i}` commitment `i` of set `s`
and `L` the linearized commitment,

`final_com = Σ_{s,i} x4^s · x1^i · C_{s,i} + x4^n · f_com`, where a term `C_{s,i} = L` is
`Σ_j (1 - x^n) · (x^(n-1))^j · Q_j + Σ_k b_k · S_k`

for the limbs `Q_j`, the selector commitments `S_k` and the selector buckets `b_k`; and
`v = Σ_s x4^s · q_s + x4^n · f(x3)`. The powers are the stored ones (low 128 bits when truncated).

| Slot | Use | Meaning |
| --- | --- | --- |
| `data` at `X4_MPTR`, `Q_EVAL_CPTR_MPTR`, `F_EVAL_MPTR` | read | `x4`, where the proof's
  evaluations at `x3` are in calldata, `f(x3)` |
| `data` at `QUOTIENT_MPTR` | read, two words | `x^(n-1)` and `1 - x^n` |
| `data` from `X1_POWERS_MPTR` | read | the powers of `x1` |
| `vk`, `data` at the commitments | read, four words each | the points |
| `sel[0 …]` | read | the selector buckets |
| `msm[0 … 5 n)` | written, then read by the call | the `n` pairs, five words each |
| `data` at `FINAL_COM_MPTR` | written by the call | the commitment |
| `data` at `V_MPTR` | written | the value |

**The buckets and the frame.** The frame starts at the word after the last bucket
(`OpeningSchedule.scratch`), and the buckets are read when most of the frame is already written. A
frame that started earlier would overwrite buckets before they are read; the check then rejects the
read (a control of `test/nightfall/PcsPieces.lean`).

## Main statements
* `pairPC_toACode`: one pair with the decorations dropped (`rfl`).

## Proof strategy
`rfl`.

## Assumptions
`OpeningSchedule.wf`.

## Not covered
The block that recomputes one commitment per set for the trace (`mod.rs:1159-1283`): the first
version of the certified generator excludes the trace option.

## References
Rust `proofs/solidity-verifier/src/lowering/kzg/mod.rs:1529-1688` ("Block 5"); deployed contract
lines 3187–3380. SPEC §8.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- **Where a multi-scalar multiplication's input is written.** -/
structure MsmFrame where
  /-- The region. -/
  reg : RegionName
  /-- Its first word that is used. -/
  ix : Nat
  /-- That word's address. -/
  addr : Nat

/-- **Pair `k`**: the point at `src` (slot `sl`), then its scalar (`mod.rs:1653-1658`). -/
def pairPC (fr : MsmFrame) (k : Nat) (src : PExpr) (sl : RegionName × Nat) (e : PExpr) :
    List PCode :=
  [copyPt (pm (fr.addr + 160 * k)) fr.reg (fr.ix + 5 * k) src sl,
   .store (pm (fr.addr + 160 * k + 128)) fr.reg (fr.ix + 5 * k + 4) e]

/-- **Pair `k` with the decorations dropped**: the copy of the point's four words from the slot
    `sl`, then the store of its scalar in the fifth word. -/
theorem pairPC_toACode (fr : MsmFrame) (k : Nat) (src : PExpr) (sl : RegionName × Nat)
    (e : PExpr) : toACodeL (pairPC fr k src sl e) =
      [.copyM (.lit (fr.addr + 160 * k)) fr.reg (fr.ix + 5 * k) src.toAExpr sl.1 sl.2 4,
       .store (.lit (fr.addr + 160 * k + 128)) fr.reg (fr.ix + 5 * k + 4) e.toAExpr] := rfl

namespace OpeningSchedule

variable (S : OpeningSchedule)

/-- The schedule's frame: the region `msm`, from the word after the selector buckets
    (`pcs_final_msm_scratch_mptr`). -/
def msmFrame : MsmFrame := ⟨.msm, 0, S.scratch⟩

/-- `lin_query_scalar_k`: the scalar of the linearized commitment, whose first pair is `k`. -/
abbrev linQ (k : Nat) : String := idxName "lin_query_scalar_" k
/-- `lin_cur_scalar_k`: the scalar of the current limb. -/
abbrev linC (k : Nat) : String := idxName "lin_cur_scalar_" k

/-- **The scalar of commitment `i` of set `s`**, `x4^s · x1^i`, with the factors 1 left out
    (`scalar_expr`, `mod.rs:1587-1602`). -/
def scalarOf (s i : Nat) : PExpr :=
  let x1p := if i = 0 then pd 1 else S.winLd .x1Powers i
  let x4p := pv (idxName "x4_pow_" s)
  if s = 0 then x1p else if i = 0 then x4p else pmulmod x1p x4p (pv "r")

/-- Limb `j` of the quotient's commitment, whose first is pair `k`; then the step to the next
    limb's scalar, unless it is the last (`mod.rs:1619-1635`). -/
def limbPC (fr : MsmFrame) (k j : Nat) : List PCode :=
  pairPC fr (k + j) (padd (pn "QUOTIENT_LIMB_COMMS_MPTR_BASE" S.limbMptr) (pm (128 * j)))
    (S.slot (S.limbMptr + 128 * j)) (pv (linC k)) ++
  if j + 1 = S.numQuotients then [] else
    [.assign (linC k) (pmulmod (pv (linC k)) (pv "lin_x_split") (pv "r"))]

/-- Simple selector `j`, whose commitment is at `a`: its scalar is the commitment's times the
    selector's bucket (`mod.rs:1637-1651`). -/
def selectorPC (fr : MsmFrame) (k j a : Nat) : List PCode :=
  pairPC fr (k + S.numQuotients + j) (ph a) (S.slot a)
    (pmulmod (pv (linQ k))
      (.load (padd (pn "SELECTOR_ACC_MPTR" S.selMptr) (pm (32 * j))) .sel j) (pv "r"))

/-- **The linearized commitment**, from pair `k`: its scalar `e`, the limbs, the selectors
    (`mod.rs:1611-1651`). -/
def linearizedPC (fr : MsmFrame) (k : Nat) (e : PExpr) : List PCode :=
  [.letE (linQ k) e,
   .letE (linC k) (pmulmod (pv (linQ k)) (pv "lin_one_minus_x_n") (pv "r"))] ++
  ((List.range S.numQuotients).flatMap (S.limbPC fr k)) ++
  S.selectorComs.zipIdx.flatMap fun (a, j) => S.selectorPC fr k j a

/-- The pairs of commitment `i` of set `s`, from pair `k` (`mod.rs:1605-1661`). -/
def comPairsPC (fr : MsmFrame) (k s i : Nat) : ComRef → List PCode
  | .point a => pairPC fr k (ph a) (S.slot a) (S.scalarOf s i)
  | .identity => []
  | .linearization => S.linearizedPC fr k (S.scalarOf s i)

/-- **The pairs of a list of commitments**, from pair `k`: the loop of `mod.rs:1604-1662` with its
    counter `pair_idx`. -/
def pairsPC (fr : MsmFrame) : Nat → List (Nat × Nat × ComRef) → List PCode
  | _, [] => []
  | k, (s, i, c) :: es => S.comPairsPC fr k s i c ++ pairsPC fr (k + S.comTerms c) es

/-- **The sub-block**, with its input in the frame `fr`: the challenge and the three values read
    once, the powers of `x4` and `v` (`x4BlockPC`), the pairs, the pair of the commitment to `f`,
    the call, `v` stored (`mod.rs:1529-1687`). -/
def finalMsmPC (site : Nat) (fr : MsmFrame := S.msmFrame) : List PCode :=
  let n := S.sets.length
  [.pre (Comments.Opening.finalMsm S.msmTerms)
     (x4GluePC (S.at' .x4) (S.ix .x4) .data),
   .letE "lin_x_split" (S.ld .quotient),
   .letE "lin_one_minus_x_n" (S.winLd .quotient 1),
   .letE "Q_EVAL_CPTR" (S.ld .qEvalCptr)] ++
  x4BlockPC n S.truncated (S.at' .fEval) .data (S.ix .fEval) ++
  S.pairsPC fr 0 S.entries ++
  pairPC fr (S.msmTerms - 1) (S.adr .fCom) (.data, S.ix .fCom) (pv (idxName "x4_pow_" n)) ++
  [flagCallIfPC "success" site
     { addr := 0x0c, inE := pm fr.addr, inR := fr.reg, inI := fr.ix, inW := 5 * S.msmTerms,
       outE := S.adr .finalCom, outR := .data, outI := S.ix .finalCom, outW := 4,
       inF := .hexMin, outF := .hexMin },
   .store (S.adr .v) .data (S.ix .v) (pv "v")]

end OpeningSchedule

end Midfall.Ir
