import Midfall.Examples.Qvm

/-!
# Midfall.Examples.QvmMore: the instructions Nightfall does not use, run and checked

## Purpose
Tests of the quotient interpreter on the instructions that the deployed Nightfall program does not
have, and on `modarith7` with each of its four combinations of flags. For each: a program that
`Qvm.wf` and the check accept, the numbers `Qvm.run` computes, and programs that both reject.
The configuration and the start state are those of `Qvm.lean`. Layer: examples (SPEC §3).

## Main definitions
* `folded`, `computes`, `pinned`: how a test program ends, what it computes, which bytes it needs.
* `pMul`, `pAddConst`, `pAddProd`, `pRun`, `pLin7`, `pFlags`: the test programs.

## Main statements
None: `#guard`s.

## Proof strategy
Evaluation.

## Assumptions
None.

## References
`Midfall/Examples/Qvm.lean` (`good`, `bad`, `ran`, `cfg0`: constants 5, 7, 9; data word `i` is
`10 + i`; bucket 1 is 101, power 3 is 8, `y = 2`).
-/
set_option autoImplicit false

namespace Midfall.Examples.Qvm
open Midfall.Ir Midfall.Ir.Qvm

/-- `p`, then its value folded into bucket 1 with power 3: `ran` ends in `[v, 6, 808 + v]` for the
    value `v`. -/
def folded (p : List QInstr) : List QInstr := p ++ [.foldSelector 1 3]
/-- `folded p` is accepted, by `Qvm.wf` and by the check, and folds the value `v`. -/
def computes (p : List QInstr) (v : Nat) : Bool :=
  good (folded p) && ran (folded p) == [v % 1000003, 6, (808 + v) % 1000003]
/-- `wf` and the check accept `p`, and the check rejects it when program byte `k` is changed. -/
def pinned (p : List QInstr) (k : Nat) : Bool :=
  good p && verdictCL cfg0 (flipRom p (32 * cfg0.pre.length + k) 0x77) p == none

/-! ### `push_const_u8`, `add_const_u8`, `mul` -/

/-- `(7 + 9) · data[3]` (12 bytes with the fold). -/
def pMul : List QInstr := [.pushConstU8 1, .addConstU8 2, .pushMem (dAt 12 3), .mul]
#guard computes pMul ((7 + 9) * 13)
-- The constants' indices (program bytes 1 and 3) are in the payload.
#guard pinned (folded pMul) 1 && pinned (folded pMul) 3
-- A constant past the table (index 3); `mul` with nothing below the top.
#guard bad (folded [.pushConstU8 3]) && bad (folded [.pushConstU8 0, .addConstU8 3])
#guard bad (folded [.pushConstU8 0, .mul])
-- Five pushes need four spilled words, the whole stack; six need five.
#guard good (folded (List.replicate 5 (.pushConstU8 0) ++ List.replicate 4 .mul))
#guard bad (folded (List.replicate 6 (.pushConstU8 0) ++ List.replicate 5 .mul))

/-! ### `add_mul_const_u8_mem_u16` -/

/-- `7 + 9 · data[6]` (10 bytes with the fold). -/
def pAddConst : List QInstr := [.pushConstU8 1, .addConstMem (dAt 10 6) 2]
#guard computes pAddConst (7 + 9 * 16)
-- The pointer's two bytes and the constant's index (program bytes 3 to 5).
#guard [3, 4, 5].all (pinned (folded pAddConst))
-- A pointer one word past the data, a pointer between two words, a constant past the table.
#guard bad (folded [.pushConstU8 1, .addConstMem (dAt 10 8) 2]) &&
  bad (folded [.pushConstU8 1, .addConstMem (dAt 10 6 + 1) 2]) &&
  bad (folded [.pushConstU8 1, .addConstMem (dAt 10 6) 3])

/-! ### `add_mul_mem_mem` -/

/-- `7 + data[6] · data[2]` (11 bytes with the fold). -/
def pAddProd : List QInstr := [.pushConstU8 1, .addProd (dAt 11 6) (dAt 11 2)]
#guard computes pAddProd (7 + 16 * 12)
-- The two pointers (program bytes 3 to 6).
#guard [3, 4, 5, 6].all (pinned (folded pAddProd))
-- Each pointer one word past the data.
#guard bad (folded [.pushConstU8 1, .addProd (dAt 11 8) (dAt 11 2)]) &&
  bad (folded [.pushConstU8 1, .addProd (dAt 11 6) (dAt 11 8)])

/-! ### `run_add_mul_mem_mem_const_u8` -/

/-- `7 + data[6] · data[2] · 9 + data[0] · data[7] · 5 + data[1] · data[1] · 7` (24 bytes with the
    fold). -/
def pRun : List QInstr := [.pushConstU8 1, .runProdConst
  [(dAt 24 6, dAt 24 2, 2), (dAt 24 0, dAt 24 7, 0), (dAt 24 1, dAt 24 1, 1)]]
#guard computes pRun (7 + 16 * 12 * 9 + 10 * 17 * 5 + 11 * 11 * 7)
-- Every operand byte: the two of the count, then five per term (program bytes 3 to 19).
#guard (List.range 17).all fun k => pinned (folded pRun) (3 + k)
-- A run of no term; a run that ends the program (the last read runs over the program's end).
#guard computes [.pushConstU8 1, .runProdConst []] 7
-- In the last term: a pointer past the data, a constant past the table.
#guard bad (folded [.pushConstU8 1, .runProdConst [(dAt 14 0, dAt 14 8, 0)]]) &&
  bad (folded [.pushConstU8 1, .runProdConst [(dAt 14 0, dAt 14 7, 3)]])

/-! ### `lin7` -/

/-- `7 · Σ c_i · data[i]` over seven terms (29 bytes with the fold); the sum is pushed on a live
    top, which is spilled. -/
def pLin7 : List QInstr := [.pushConstU8 1, .lin7 (seven 29), .mul]
#guard computes pLin7
  (7 * ((List.range 7).map fun i => [5, 7, 9].getD (i % 3) 0 * (10 + i)).sum)
-- Every operand byte (program bytes 3 to 23), except the pointers' high bytes, which are 0x11.
#guard (List.range 21).all fun k => pinned (folded pLin7) (3 + k)
-- A constant past the table in the last term, a pointer past the data in the first.
#guard bad (folded [.lin7 ((seven 26).take 6 ++ [(3, dAt 26 0)])]) &&
  bad (folded [.lin7 ((0, dAt 26 8) :: (seven 26).drop 1)])
-- Six terms: `wf` rejects them.
#guard !Qvm.wf cfg0 (folded [.lin7 ((seven 26).take 6)])

/-! ### `modarith7`, every combination of flags -/

/-- One `LIN7` block, with a condition (`data[1] = 11`, flag 1) and a seed (constant 9, flag 2) or
    without. -/
def pFlags (c s : Bool) : List QInstr :=
  let n := 32 + 2 * c.toNat + s.toNat
  [.modarith7 ⟨if c then some (dAt n 1) else none, if s then some 2 else none, [seven n],
    [], [], [], []⟩]
#guard (encodeProg (folded (pFlags false false))).length == 32
#guard [false, true].all fun c => [false, true].all fun s =>
  let L := ((List.range 7).map fun i => [5, 7, 9].getD (i % 3) 0 * (10 + i)).sum
  computes (pFlags c s) ((if c then 11 else 1) * ((if s then 9 else 0) + L))

end Midfall.Examples.Qvm
