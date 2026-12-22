import Midfall.Ir.Layout

/-!
# Midfall.Ir.Blocks.Regions: the memory regions of the whole main block

## Purpose
Every block builder names the memory it touches by a region and a word index. This file fixes the
names once, so that blocks written apart can be put in one program: a word one block writes and
another reads must have the same name in both, since the check treats a word written under one name
as lost under every other (`Midfall.Ir.DSet`).

## The convention
| region | starts at | holds | written by, read by |
|---|---|---|---|
| `vk` | `VK_MPTR` | the key's payload, read-only | the key load; every block |
| `data` | `CHALLENGE_MPTR`, the word after the payload | every word that outlives the block that
  writes it: challenges, commitments, evaluations, Lagrange values, the quotient's value, the
  opening's points and power tables, up to `SELECTOR_ACC_MPTR` | every block |
| `sel` | `SELECTOR_ACC_MPTR` | the selector buckets | the quotient; the opening |
| `numer`, `spow`, `stack` | after `sel` | the interpreter's accumulator, powers of `y`, stack | the
  quotient |
| `inv` | `SELECTOR_ACC_MPTR` | the scratch of `batch_invert`, before the buckets are used | the
  Lagrange block |
| `msm` | after `sel` | the frame of the last multi-scalar multiplication, after the interpreter is
  done | the opening |
| `ptr0` … `ptr7` | after `sel` | fixed tables (`Midfall.Ir.Layout.tabs`): the addresses of the
  evaluations that a loop of the opening reads, one table per point set | the opening |
| `tr`, `acc`, `pcs`, `bat`, `pair`, `out` | `TRANSCRIPT_MPTR` | scratch below the payload, one name
  per user: the transcript buffer, the accumulator's decoding, the opening's two-point sums, the
  accumulator's batching, the frame of `ec_pairing`, the returned word | that user alone |
| `fr` | the frame of `scalar_inv` | its six words | `scalar_inv` |

* Scratch regions overlap each other on purpose: each user writes its frame before reading it, and
  the check verifies that it does.
* All the regions below the payload start at `TRANSCRIPT_MPTR`, so a word's index is the same under
  each name (`lowIx`).
* The index of a word is computed from its address (`dataIx`, `lowIx`), so a builder that knows a
  constant's value needs no second number for the annotation. An index is not trusted: the check
  compares it with the address.

## Main definitions
* `MainMap`: the addresses and sizes the regions are made of. `MainMap.table`: the regions.
* `dataIx`, `lowIx`: the index of an address. `evalTab`: the names of the opening's tables.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
SPEC §5.2, §6; PLAN §3 decision 62. Rust: `proofs/solidity-verifier/src/lowering/layout/memory.rs`.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- The word of the region `data` at the address `a`; `d` is the region's address,
    `CHALLENGE_MPTR`. -/
def dataIx (d a : Nat) : Nat := (a - d) / 32

/-- The word of a scratch region below the payload at the address `a`; `t` is the regions' address,
    `TRANSCRIPT_MPTR`. -/
def lowIx (t a : Nat) : Nat := (a - t) / 32

/-- The name of the fixed table of point set `s`: the addresses of the evaluations its loop reads.
    `MainMap.table` has the first eight; a verifier with more point sets needs more. -/
def evalTab (s : Nat) : RegionName := s!"ptr{s}"

/-- **The memory map of the main block**: where its regions start and end. The fields are the
    values of the Solidity constants named in their comments. -/
structure MainMap where
  /-- `TRANSCRIPT_MPTR`: where scratch below the payload starts. -/
  low : Nat
  /-- The frame of `scalar_inv`, just below the payload. -/
  frame : Nat
  /-- `VK_MPTR`. -/
  vk : Nat
  /-- `CHALLENGE_MPTR`: the end of the payload. -/
  dataBase : Nat
  /-- `SELECTOR_ACC_MPTR` (`BATCH_INV_SCRATCH_MPTR` has the same value). -/
  sel : Nat
  /-- The number of selector buckets. -/
  nsel : Nat
  /-- The interpreter's accumulator, the word after the buckets. The last multi-scalar
      multiplication's frame starts there too. -/
  numer : Nat
  /-- Power 0 of `y`. -/
  spow : Nat
  /-- The number of powers, 0 included. -/
  npow : Nat
  /-- The base of the interpreter's stack. -/
  stack : Nat
  /-- The end of generated memory (`TRACE_U256_MPTR`). -/
  top : Nat
  deriving Repr

/-- **The regions**, by name. The read-only region is `vk`. -/
def MainMap.table (m : MainMap) : List (RegionName × Region) :=
  let low : Region := ⟨m.low, (m.vk - m.low) / 32⟩
  [("data", ⟨m.dataBase, (m.sel - m.dataBase) / 32⟩),
   ("vk", ⟨m.vk, (m.dataBase - m.vk) / 32⟩),
   ("sel", ⟨m.sel, m.nsel⟩),
   ("numer", ⟨m.numer, 1⟩),
   ("spow", ⟨m.spow, m.npow⟩),
   ("stack", ⟨m.stack, (m.top - m.stack) / 32⟩),
   ("inv", ⟨m.sel, (m.top - m.sel) / 32⟩),
   ("msm", ⟨m.numer, (m.top - m.numer) / 32⟩),
   ("tr", low), ("acc", low), ("pcs", low), ("bat", low), ("pair", low), ("out", low),
   ("fr", ⟨m.frame, 6⟩), ("fmp", ⟨0x40, 1⟩)] ++
  (List.range 8).map fun s => (evalTab s, ⟨m.numer, (m.top - m.numer) / 32⟩)

end Midfall.Ir
