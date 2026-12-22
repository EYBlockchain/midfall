import Midfall.Ir.Blocks.Quotient.Modarith7

/-!
# Midfall.Ir.Blocks.Quotient.Records: the arms made of records

## Purpose
The arms of the quotient interpreter whose operands are records of a constant's index and pointers,
read as one word: the fused additions of a product to the top, alone or in a run, and the sum of
seven terms. The deployed Nightfall program has none of them; other recorded circuits do. They are
made of the pieces of `modarith7` (`Modarith7.lean`): the read of a record, the terms. Layer 2
(`Ir`) of SPEC §5.3.

## Main definitions
* `addConstMemPC`: `0x13`, add to the top a constant times a word.
* `addProdPC`: `0x14`, add to the top the product of two words.
* `runItemPC`, `runPC`: `0x15`, add to the top a counted list of such products times constants.
* `lin7PrePC`, `lin7LoopPC`, `lin7PC`: `0x1c`, push a linear combination of seven words.

| Slot | Use |
| --- | --- |
| `stack[depth]` | written by `0x1c` when a value is on top |
| `data[…]` | the words at the pointers |
| `vk[…]` | pointers, constants |

## Main statements
* `addConstMemPC_toACode`, `addProdPC_toACode`, `runPC_toACode`, `lin7PC_toACode`: the arms,
  decorations dropped (`rfl`).

## Proof strategy
`rfl`.

## Assumptions
None.

## References
SPEC §18.10; template `QuotientNumeratorBlock.yul` lines 632–644 (`0x13`), 647–656
(`0x14`), 659–683 (`0x15`), 771–801 (`0x1c`).
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm

section
variable (cfg : QCfg) (len : Nat) (ro : Rom)

/-- **Opcode `0x13`** (`add_mul_const_u8_mem_u16`), operands at program byte `k`: the word at `t.1`,
    times constant `t.2`, is added to the top. -/
def addConstMemPC (k : Nat) (t : Nat × Nat) : List PCode :=
  prePC [c' "Operand layout: u16 ptr, u8 const_idx."]
    (recReadPC cfg ro k [("q_ptr", .w 0), ("qconst", .b 2)] (pd 3) ++
      [accToPC "q_top" (pmulmod (.load (pv "q_ptr") "data" (dIdx cfg len t.1))
        (constReadPX cfg t.2) (pv "r"))])

/-- **Opcode `0x14`** (`add_mul_mem_mem`), operands at program byte `k`: the product of the words at
    `t.1` and `t.2` is added to the top. -/
def addProdPC (k : Nat) (t : Nat × Nat) : List PCode :=
  prePC [c' "Operand layout: u16 lhs_ptr, u16 rhs_ptr. This is",
      c' "the unit-coefficient sibling of opcode 0x12."]
    (recReadPC cfg ro k [("q_lhs", .w 0), ("q_rhs", .w 2)] (ph 4) ++
      [.assign "q_top" (.op3 .addmod (pv "q_top")
        (pmulmod (.load (pv "q_lhs") "data" (dIdx cfg len t.1))
          (.load (pv "q_rhs") "data" (dIdx cfg len t.2)) (pv "r")) (pv "r"))])

/-- One term of a run, at program byte `k`: the word at `t.1`, times the word at `t.2.1`, times
    constant `t.2.2`, is added to the top. -/
def runItemPC (k : Nat) (t : Nat × Nat × Nat) : List PCode :=
  recReadPC cfg ro k [("q_lhs", .w 0), ("q_rhs", .w 2), ("qconst", .b 4)] (pd 5) ++
    [accToPC "q_top" (prodTermPX cfg (.load (pv "q_lhs") "data" (dIdx cfg len t.1))
      (.load (pv "q_rhs") "data" (dIdx cfg len t.2.1)) t.2.2)]

/-- **Opcode `0x15`** (`run_add_mul_mem_mem_const_u8`), operands at program byte `k`: the number of
    terms, then the terms `ts`, five bytes each. The loop has no counter: it runs until the cursor
    is at the end of the terms. -/
def runPC (k : Nat) (ts : List (Nat × Nat × Nat)) : List PCode :=
  [.pre [c' "Operand layout: u16 count followed by `count`",
         c' "packed 0x12-style payloads. The run header saves a",
         c' "dispatch per term in long affine product chains."]
     (.letE "q_count" (.rom (.top 2) (pv "q_pc") ts.length)),
   advPC 2,
   .letE "q_run_end" (padd (pv "q_pc") (.op2 .mul (pv "q_count") (pd 5))),
   .forN ts.length [] (.op2 .lt (pv "q_pc") (pv "q_run_end")) (fun _ => [])
     (fun j => runItemPC cfg len ro (k + 2 + 5 * j) (ts.getD j (0, 0, 0))) .lineSp]

/-- What `0x1c` does before its loop, `d` words spilled: the spill, then the accumulator at 0. -/
def lin7PrePC (d : Nat) : List PCode :=
  prePC [c' "LIN7: sum_i coeff[i] * value[i] over Fr.",
      c' "Typical Rust origin: foreign/gates/norm.rs",
      c' "normalization and foreign/gates/mul.rs base-power",
      c' "sums for x/y/z limbs.",
      c' "",
      c' "Operand layout: seven repeated {u8 const_idx,",
      c' "u16 ptr} pairs. The result is pushed as a fresh",
      c' "stack value."]
    [spillPC d, .letE "q_acc" (pd 0)]

/-- The loop of `0x1c`: term `j` is at program byte `k + 3 j`. -/
def lin7LoopPC (k : Nat) (ts : List (Nat × Nat)) : PCode :=
  .pre [c' "Accumulate exactly seven limbs, matching the",
      c' "generated foreign-field limb width."]
    (cloopPC 7 "q_i" (pd 7) fun j => term3PC cfg ro (k + 3 * j) "q_ptr" ++
      [accAddPC (linTermPX cfg len (ts.getD j (0, 0)))])

/-- **Opcode `0x1c`** (`lin7`), operands at program byte `k`, `d` words spilled: push the sum of the
    seven terms `ts` (constant, address). -/
def lin7PC (k d : Nat) (ts : List (Nat × Nat)) : List PCode :=
  lin7PrePC d ++ [lin7LoopPC cfg len ro k ts, .assign "q_top" (pv "q_acc"),
    .assign "q_has_top" (pd 1)]

/-- `0x13`, decorations dropped. -/
theorem addConstMemPC_toACode (k : Nat) (t : Nat × Nat) :
    toACodeL (addConstMemPC cfg len ro k t) =
      [.letE "q_word" (.rom .word (av "q_pc") (wAt cfg ro k)),
       .letE "q_ptr" (.op2 .shr (al 240) (av "q_word")),
       .letE "qconst" (.op2 .byte (al 2) (av "q_word")),
       .assign "q_pc" (aadd (av "q_pc") (al 3)),
       .assign "q_top" (.op3 .addmod (av "q_top") (.op3 .mulmod
         (.load (av "q_ptr") "data" (dIdx cfg len t.1)) (constReadPX cfg t.2).toAExpr (av "r"))
         (av "r"))] := rfl

/-- `0x14`, decorations dropped. -/
theorem addProdPC_toACode (k : Nat) (t : Nat × Nat) : toACodeL (addProdPC cfg len ro k t) =
    [.letE "q_word" (.rom .word (av "q_pc") (wAt cfg ro k)),
     .letE "q_lhs" (.op2 .shr (al 240) (av "q_word")),
     .letE "q_rhs" (.op2 .and (.op2 .shr (al 224) (av "q_word")) (al 0xffff)),
     .assign "q_pc" (aadd (av "q_pc") (al 4)),
     .assign "q_top" (.op3 .addmod (av "q_top") (.op3 .mulmod
       (.load (av "q_lhs") "data" (dIdx cfg len t.1)) (.load (av "q_rhs") "data" (dIdx cfg len t.2))
       (av "r")) (av "r"))] := rfl

/-- A term of a run, decorations dropped. -/
theorem runItemPC_toACode (k : Nat) (t : Nat × Nat × Nat) : toACodeL (runItemPC cfg len ro k t) =
    [.letE "q_word" (.rom .word (av "q_pc") (wAt cfg ro k)),
     .letE "q_lhs" (.op2 .shr (al 240) (av "q_word")),
     .letE "q_rhs" (.op2 .and (.op2 .shr (al 224) (av "q_word")) (al 0xffff)),
     .letE "qconst" (.op2 .byte (al 4) (av "q_word")),
     .assign "q_pc" (aadd (av "q_pc") (al 5)),
     .assign "q_top" (.op3 .addmod (av "q_top") (.op3 .mulmod (.op3 .mulmod
       (.load (av "q_lhs") "data" (dIdx cfg len t.1))
       (.load (av "q_rhs") "data" (dIdx cfg len t.2.1)) (av "r")) (constReadPX cfg t.2.2).toAExpr
       (av "r")) (av "r"))] := rfl

/-- `0x15`, decorations dropped. -/
theorem runPC_toACode (k : Nat) (ts : List (Nat × Nat × Nat)) : toACodeL (runPC cfg len ro k ts) =
    [.letE "q_count" (.rom (.top 2) (av "q_pc") ts.length),
     .assign "q_pc" (aadd (av "q_pc") (al 2)),
     .letE "q_run_end" (aadd (av "q_pc") (.op2 .mul (av "q_count") (al 5))),
     .forN ts.length [] (.op2 .lt (av "q_pc") (av "q_run_end")) (fun _ => [])
       (fun j => toACodeL (runItemPC cfg len ro (k + 2 + 5 * j) (ts.getD j (0, 0, 0))))] := rfl

/-- `0x1c`, decorations dropped. -/
theorem lin7PC_toACode (k d : Nat) (ts : List (Nat × Nat)) : toACodeL (lin7PC cfg len ro k d ts) =
    [(spillPC d).toACode, .letE "q_acc" (al 0), (cloopPC 7 "q_i" (pd 7) fun j =>
      term3PC cfg ro (k + 3 * j) "q_ptr" ++
        [accAddPC (linTermPX cfg len (ts.getD j (0, 0)))]).toACode,
     .assign "q_top" (av "q_acc"), .assign "q_has_top" (al 1)] := rfl

end

end Midfall.Ir.Qvm
