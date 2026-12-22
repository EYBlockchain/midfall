import Midfall.Ir.Blocks.Quotient.Arms

/-!
# Midfall.Ir.Blocks.Quotient.Modarith7: the interpreter's arm `modarith7`

## Purpose
Opcode `0x21` pushes one fused affine value over seven-limb blocks: a header (flags, optional
condition pointer, optional seed, five counts), five counted groups of terms, and a tail. The
arm has eight loops, all of the one shape `cloopPC`. This file writes it as decorated code: one
value, printed and proved about (SPEC §9, "Text"). Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `cloopPC`: the counted loop `for { let i := 0 } lt(i, bound) { i := add(i, 1) } { … }`.
* `accToPC`, `accAddPC`: one term added to an accumulator, to `q_acc`.
* `Fld`, `recReadPC`: a field of a record, the read of a record; `term3PC`, `prodReadPC`: two
  instances; `rowHeadPC`: the head of a row.
* `linTermPX`, `prodTermPX`: the terms.
* `linGroupPC`, `rowGroupPC`, `pairGroupPC`, `memGroupPC`, `prodGroupPC`: the five groups.
* `MA7.kCounts`, `MA7.kLin`, …: the program byte each part starts at (annotations only).
* `ma7PrePC`, `ma7GroupsPC`, `ma7PostPC`, `modarith7PC`: the arm.

A term's addition prints

```
q_acc := addmod(
    q_acc,
    mulmod(mload(add(q_const_mptr, shl(5, qconst))), mload(q_ptr), r),
    r
)
```

| Slot | Use |
| --- | --- |
| `stack[depth]` | written when a value is on top |
| `data[…]` | the words at the pointers of the terms and of the condition |
| `vk[…]` | flags, pointers, counts, constants |

## Main statements
* `cloopPC_toACode`, `accToPC_toACode`, `accAddPC_toACode`, `term3PC_toACode`, `rowHeadPC_toACode`,
  `prodReadPC_toACode`, `linTermPX_toAExpr`, `prodTermPX_toAExpr`: the pieces of the groups,
  decorations dropped (`rfl`).
* `ma7PrePC_toACode`, `ma7PostPC_toACode`: the header and the tail, decorations dropped (`rfl`).

## Proof strategy
`rfl`.

## Assumptions
None.

## References
SPEC §18.10; template `QuotientNumeratorBlock.yul` lines 888–1045 (header 890–941, `LIN7`
943–956, `BILIN7_ROW` 958–978, `BILIN7_PAIRWISE` 980–1004, extra terms 1006–1017, extra products
1019–1035, tail 1037–1044); deployed contract lines 1683–1840.
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm

section
variable (cfg : QCfg) (len : Nat) (ro : Rom)

/-- **A counted loop**, on one line: `for { let i := 0 } lt(i, bound) { i := add(i, 1) } { … }`,
    run `n` times; iteration `j` is annotated by `body j`. -/
def cloopPC (n : Nat) (i : String) (bound : PExpr) (body : Nat → List PCode) : PCode :=
  .forN n [.letE i (pd 0)] (.op2 .lt (pv i) bound)
    (fun _ => [.assign i (padd (pv i) (pd 1))]) body .line

/-- `x := addmod(x, t, r)`, one argument per line: a term added to the accumulator `x`. -/
def accToPC (x : String) (t : PExpr) : PCode :=
  .assign x (.brk (.op3 .addmod (pv x) t (pv "r")))

/-- A term added to `q_acc`. -/
def accAddPC (t : PExpr) : PCode := accToPC "q_acc" t

/-- **A field of a record**, in the word read at the record's first byte. -/
inductive Fld
  /-- The byte `j`: a `u8` operand. -/
  | b (j : Nat)
  /-- The bytes `j` and `j + 1`: a `u16` operand. -/
  | w (j : Nat)

/-- A field's expression: `byte(j, q_word)`; `and(shr(s, q_word), 0xffff)`, where `s` leaves the
    field in the low bytes; without the mask for the leading field. -/
def Fld.px : Fld → PExpr
  | .b j => .op2 .byte (pd j) (pv "q_word")
  | .w 0 => .op2 .shr (pd 240) (pv "q_word")
  | .w j => .op2 .and (.op2 .shr (pd (8 * (32 - (j + 2)))) (pv "q_word")) (ph 0xffff)

/-- **The read of a record** at program byte `k`: `let q_word := mload(q_pc)`, one `let` per field,
    and the cursor advanced by `adv`, the record's width. -/
def recReadPC (k : Nat) (fs : List (String × Fld)) (adv : PExpr) : List PCode :=
  .letE "q_word" (.rom .word (pv "q_pc") (wAt cfg ro k)) :: fs.map (fun f => .letE f.1 f.2.px) ++
    [.assign "q_pc" (padd (pv "q_pc") adv)]

/-- **The read of a (constant, pointer) term** at program byte `k`: `let q_word := mload(q_pc)`,
    `let qconst := byte(0, q_word)`, `let ptr := and(shr(232, q_word), 0xffff)`, and the cursor
    advanced by three. -/
def term3PC (k : Nat) (ptr : String) : List PCode :=
  recReadPC cfg ro k [("qconst", .b 0), (ptr, .w 1)] (pd 3)

/-- **The head of a row** with left pointer `p`: the pointer is read, its value loaded. -/
def rowHeadPC (p : Nat) : List PCode := [
  .letE "q_lhs" (.rom (.top 2) (pv "q_pc") p),
  advPC 2,
  .letE "q_lhs_value" (.load (pv "q_lhs") "data" (dIdx cfg len p))]

/-- **The read of a (constant, pointer, pointer) term** at program byte `k`: one word, its three
    fields, and the cursor advanced by five. -/
def prodReadPC (k : Nat) : List PCode :=
  recReadPC cfg ro k [("qconst", .b 0), ("q_lhs", .w 1), ("q_rhs", .w 3)] (pd 5)

/-- The term `mulmod(constant, mload(q_ptr), r)`, constant `t.1`, pointer `t.2`. -/
def linTermPX (t : Nat × Nat) : PExpr :=
  pmulmod (constReadPX cfg t.1) (.load (pv "q_ptr") "data" (dIdx cfg len t.2)) (pv "r")

/-- The term `mulmod(mulmod(x, y, r), constant, r)`, one argument per line, constant `c`. -/
def prodTermPX (x y : PExpr) (c : Nat) : PExpr :=
  .brk (pmulmod (pmulmod x y (pv "r")) (constReadPX cfg c) (pv "r"))

/-! ### The groups -/

/-- **The `LIN7` group**: blocks of seven terms, term `(b, i)` at program byte
    `k0 + 21 b + 3 i`. -/
def linGroupPC (k0 : Nat) (lin : List (List (Nat × Nat))) : PCode :=
  cloopPC lin.length "q_lin_block" (pv "q_lin_count") fun b =>
    [cloopPC 7 "q_i" (pd 7) fun i =>
      term3PC cfg ro (k0 + 21 * b + 3 * i) "q_ptr" ++
      [accAddPC (linTermPX cfg len ((lin.getD b []).getD i (0, 0)))]]

/-- **The `BILIN7_ROW` group**: rows of a left pointer (at `k0 + 23 b`) and seven terms. -/
def rowGroupPC (k0 : Nat) (rows : List (Nat × List (Nat × Nat))) : PCode :=
  cloopPC rows.length "q_row_block" (pv "q_row_count") fun b =>
    let r := rows.getD b (0, [])
    rowHeadPC cfg len r.1 ++
    [cloopPC 7 "q_i" (pd 7) fun i =>
      let t := r.2.getD i (0, 0)
      term3PC cfg ro (k0 + 23 * b + 2 + 3 * i) "q_rhs" ++
      [accAddPC (prodTermPX cfg (pv "q_lhs_value")
        (.load (pv "q_rhs") "data" (dIdx cfg len t.2)) t.1)]]

/-- **The `BILIN7_PAIRWISE` group**: two base pointers, thirteen constants, the 49 products. The
    text writes the first advance `0x04` and the second `13`. -/
def pairGroupPC (k0 : Nat) (pairs : List (Nat × Nat × List Nat)) : PCode :=
  cloopPC pairs.length "q_pair_block" (pv "q_pairwise_count") fun b =>
    let q := pairs.getD b (0, 0, [])
    [.letE "q_pair_word" (.rom .word (pv "q_pc") (wAt cfg ro (k0 + 17 * b))),
     .letE "q_lhs_base" (.op2 .shr (pd 240) (pv "q_pair_word")),
     .letE "q_rhs_base" (.op2 .and (.op2 .shr (pd 224) (pv "q_pair_word")) (ph 0xffff)),
     .assign "q_pc" (padd (pv "q_pc") (ph 4)),
     .letE "q_coeff_pc" (pv "q_pc"), advPC 13,
     cloopPC 7 "q_i" (pd 7) fun i =>
      [.letE "q_lhs_value" (.load (padd (pv "q_lhs_base") (.op2 .shl (pd 5) (pv "q_i")))
          "data" (dIdx cfg len q.1 + i)),
       cloopPC 7 "q_j" (pd 7) fun j =>
        let c := q.2.2.getD (i + j) 0
        [.letE "qconst" (.rom .byte0 (padd (pv "q_coeff_pc") (padd (pv "q_i") (pv "q_j"))) c),
         accAddPC (prodTermPX cfg (pv "q_lhs_value")
          (.load (padd (pv "q_rhs_base") (.op2 .shl (pd 5) (pv "q_j"))) "data"
            (dIdx cfg len q.2.1 + j)) c)]]]

/-- **The extra linear terms**, term `b` at `k0 + 3 b`. -/
def memGroupPC (k0 : Nat) (mems : List (Nat × Nat)) : PCode :=
  cloopPC mems.length "q_mem_block" (pv "q_mem_count") fun b =>
    term3PC cfg ro (k0 + 3 * b) "q_ptr" ++ [accAddPC (linTermPX cfg len (mems.getD b (0, 0)))]

/-- **The extra product terms**, term `b` (constant, two pointers) at `k0 + 5 b`. -/
def prodGroupPC (k0 : Nat) (prods : List (Nat × Nat × Nat)) : PCode :=
  cloopPC prods.length "q_product_block" (pv "q_product_count") fun b =>
    let t := prods.getD b (0, 0, 0)
    prodReadPC cfg ro (k0 + 5 * b) ++
    [accAddPC (prodTermPX cfg (.load (pv "q_lhs") "data" (dIdx cfg len t.2.1))
      (.load (pv "q_rhs") "data" (dIdx cfg len t.2.2)) t.1)]

/-! ### Where the parts are -/

/-- Program byte of the counts word of a `modarith7` whose opcode is at byte `o`. -/
def MA7.kCounts (m : MA7) (o : Nat) : Nat :=
  o + 2 + (if m.cond.isSome then 2 else 0) + (if m.seed.isSome then 1 else 0)

/-- Program byte of the `LIN7` group, opcode at byte `o`: the five counts are before it. -/
def MA7.kLin (m : MA7) (o : Nat) : Nat := m.kCounts o + 5
/-- Program byte of the `BILIN7_ROW` group. -/
def MA7.kRow (m : MA7) (o : Nat) : Nat := m.kLin o + 21 * m.lin.length
/-- Program byte of the `BILIN7_PAIRWISE` group. -/
def MA7.kPair (m : MA7) (o : Nat) : Nat := m.kRow o + 23 * m.rows.length
/-- Program byte of the extra linear terms. -/
def MA7.kMem (m : MA7) (o : Nat) : Nat := m.kPair o + 17 * m.pairs.length
/-- Program byte of the extra products. -/
def MA7.kProd (m : MA7) (o : Nat) : Nat := m.kMem o + 3 * m.mems.length

/-! ### The arm -/

/-- **`modarith7`'s header**: the flags, the optional condition pointer and seed, the five counts
    from one full-word read, the spill to `stack[d]`. -/
def ma7PrePC (o d : Nat) (m : MA7) : List PCode :=
  let count := fun (x : String) (i : Nat) =>
    PCode.letE x (.op2 .byte (pd i) (pv "q_counts_word"))
  [.pre [c' "MODARITH7:",
         c' "  maybe_cond * (",
         c' "      c",
         c' "    + sum LIN7 blocks",
         c' "    + sum BILIN7_ROW blocks",
         c' "    + sum BILIN7_PAIRWISE blocks",
         c' "    + sum coeff[k] * mload(ptr[k])",
         c' "    + sum coeff[k] * mload(lhs[k]) * mload(rhs[k])",
         c' "  )",
         c' "It is a dispatch/operand-load optimization only;",
         c' "all coefficients still come from the generated",
         c' "quotient constant table.",
         c' "",
         c' "Flags:",
         c' "  bit 0: multiply the final affine sum by a memory",
         c' "         condition word.",
         c' "  bit 1: seed q_acc from a constant-table word",
         c' "         before reading the counted term blocks."]
     (.letE "q_flags" (.rom .byte0 (pv "q_pc") m.flags)),
   advPC 1,
   .letE "q_cond_ptr" (pd 0),
   .ifNZ (.op2 .and (pv "q_flags") (ph 1)) [
     .pre [c' "Optional condition pointer. When present, the",
           c' "whole identity is gated by mload(q_cond_ptr)."]
       (.assign "q_cond_ptr" (.rom (.top 2) (pv "q_pc") (m.cond.getD 0))),
     advPC 2] false,
   .pre [.blank] (.letE "q_acc" (pd 0)),
   .ifNZ (.op2 .and (pv "q_flags") (ph 2)) [
     .pre [c' "Optional constant seed for affine identities",
           c' "with a standalone constant term."]
       (.letE "qconst" (.rom .byte0 (pv "q_pc") (m.seed.getD 0))),
     advPC 1,
     .assign "q_acc" (constReadPX cfg (m.seed.getD 0))] false,
   .pre [.blank,
         c' "Five one-byte counters describe the blocks that",
         c' "follow. Each block has a fixed-width internal layout,",
         c' "so q_pc can advance without per-term tags."]
     (.letE "q_counts_word" (.rom .word (pv "q_pc") (wAt cfg ro (m.kCounts o)))),
   count "q_lin_count" 0, count "q_row_count" 1, count "q_pairwise_count" 2,
   count "q_mem_count" 3, count "q_product_count" 4,
   advPC 5,
   .pre [.blank] (spillPC d)]

/-- **`modarith7`'s five groups**, opcode at program byte `o`, each with its comment. -/
def ma7GroupsPC (o : Nat) (m : MA7) : List PCode :=
  [.pre [.blank,
         c' "LIN7 blocks: q_acc += sum_i c_i * limb_i."]
     (linGroupPC cfg len ro (m.kLin o) m.lin),
   .pre [.blank,
         c' "BILIN7_ROW blocks: q_acc += lhs * sum_i c_i * rhs_i."]
     (rowGroupPC cfg len ro (m.kRow o) m.rows),
   .pre [.blank,
         c' "BILIN7_PAIRWISE blocks: q_acc += weighted 7-by-7",
         c' "product convolution."]
     (pairGroupPC cfg len ro (m.kPair o) m.pairs),
   .pre [.blank,
         c' "Extra linear memory terms outside the 7-limb shapes."]
     (memGroupPC cfg len ro (m.kMem o) m.mems),
   .pre [.blank,
         c' "Extra binary product terms outside the 7-limb shapes."]
     (prodGroupPC cfg len ro (m.kProd o) m.prods)]

/-- **`modarith7`'s tail**: the optional condition, the push. -/
def ma7PostPC (m : MA7) : List PCode :=
  [.pre [.blank] (.ifNZ (.op2 .and (pv "q_flags") (ph 1)) [
     .pre [c' "Apply the optional gate condition last so every",
           c' "subterm shares the same selector/condition."]
       (.assign "q_acc" (pmulmod (.load (pv "q_cond_ptr") "data" (dIdx cfg len (m.cond.getD 0)))
         (pv "q_acc") (pv "r")))] false),
   .pre [c' "MODARITH7 pushes its fused identity value."] (.assign "q_top" (pv "q_acc")),
   .assign "q_has_top" (pd 1)]

/-- **Opcode `0x21`** (`modarith7`), opcode at program byte `o`, `d` words spilled: the header, the
    groups, the tail. -/
def modarith7PC (o d : Nat) (m : MA7) : List PCode :=
  ma7PrePC cfg ro o d m ++ ma7GroupsPC cfg len ro o m ++ ma7PostPC cfg len m

/-! ### The erasures -/

/-- **A counted loop, decorations dropped.** -/
theorem cloopPC_toACode (n : Nat) (i : String) (bound : PExpr) (body : Nat → List PCode) :
    (cloopPC n i bound body).toACode =
      .forN n [.letE i (al 0)] (.op2 .lt (av i) bound.toAExpr)
        (fun _ => [.assign i (aadd (av i) (al 1))]) (fun j => toACodeL (body j)) := rfl

/-- The accumulation of a term, decorations dropped. -/
theorem accToPC_toACode (x : String) (t : PExpr) : (accToPC x t).toACode =
    .assign x (.op3 .addmod (av x) t.toAExpr (av "r")) := rfl

/-- The accumulation in `q_acc`, decorations dropped. -/
theorem accAddPC_toACode (t : PExpr) : (accAddPC t).toACode =
    .assign "q_acc" (.op3 .addmod (av "q_acc") t.toAExpr (av "r")) := rfl

/-- The read of a (constant, pointer) term, decorations dropped. -/
theorem term3PC_toACode (k : Nat) (ptr : String) : toACodeL (term3PC cfg ro k ptr) =
    [.letE "q_word" (.rom .word (av "q_pc") (wAt cfg ro k)),
     .letE "qconst" (.op2 .byte (al 0) (av "q_word")),
     .letE ptr (.op2 .and (.op2 .shr (al 232) (av "q_word")) (al 0xffff)),
     .assign "q_pc" (aadd (av "q_pc") (al 3))] := rfl

/-- The head of a row, decorations dropped. -/
theorem rowHeadPC_toACode (p : Nat) : toACodeL (rowHeadPC cfg len p) =
    [.letE "q_lhs" (.rom (.top 2) (av "q_pc") p), .assign "q_pc" (aadd (av "q_pc") (al 2)),
     .letE "q_lhs_value" (.load (av "q_lhs") "data" (dIdx cfg len p))] := rfl

/-- The read of a product term, decorations dropped. -/
theorem prodReadPC_toACode (k : Nat) : toACodeL (prodReadPC cfg ro k) =
    [.letE "q_word" (.rom .word (av "q_pc") (wAt cfg ro k)),
     .letE "qconst" (.op2 .byte (al 0) (av "q_word")),
     .letE "q_lhs" (.op2 .and (.op2 .shr (al 232) (av "q_word")) (al 0xffff)),
     .letE "q_rhs" (.op2 .and (.op2 .shr (al 216) (av "q_word")) (al 0xffff)),
     .assign "q_pc" (aadd (av "q_pc") (al 5))] := rfl

/-- A linear term, formats dropped. -/
theorem linTermPX_toAExpr (t : Nat × Nat) : (linTermPX cfg len t).toAExpr =
    .op3 .mulmod (constReadPX cfg t.1).toAExpr
      (.load (av "q_ptr") "data" (dIdx cfg len t.2)) (av "r") := rfl

/-- A product term, formats dropped. -/
theorem prodTermPX_toAExpr (x y : PExpr) (c : Nat) : (prodTermPX cfg x y c).toAExpr =
    .op3 .mulmod (.op3 .mulmod x.toAExpr y.toAExpr (av "r")) (constReadPX cfg c).toAExpr
      (av "r") := rfl

/-- The header, decorations dropped. -/
theorem ma7PrePC_toACode (o d : Nat) (m : MA7) : toACodeL (ma7PrePC cfg ro o d m) =
    [.letE "q_flags" (.rom .byte0 (av "q_pc") m.flags),
     .assign "q_pc" (aadd (av "q_pc") (al 1)),
     .letE "q_cond_ptr" (al 0),
     .ifNZ (.op2 .and (av "q_flags") (al 1)) [
       .assign "q_cond_ptr" (.rom (.top 2) (av "q_pc") (m.cond.getD 0)),
       .assign "q_pc" (aadd (av "q_pc") (al 2))],
     .letE "q_acc" (al 0),
     .ifNZ (.op2 .and (av "q_flags") (al 2)) [
       .letE "qconst" (.rom .byte0 (av "q_pc") (m.seed.getD 0)),
       .assign "q_pc" (aadd (av "q_pc") (al 1)),
       .assign "q_acc" (constReadPX cfg (m.seed.getD 0)).toAExpr],
     .letE "q_counts_word" (.rom .word (av "q_pc") (wAt cfg ro (m.kCounts o))),
     .letE "q_lin_count" (.op2 .byte (al 0) (av "q_counts_word")),
     .letE "q_row_count" (.op2 .byte (al 1) (av "q_counts_word")),
     .letE "q_pairwise_count" (.op2 .byte (al 2) (av "q_counts_word")),
     .letE "q_mem_count" (.op2 .byte (al 3) (av "q_counts_word")),
     .letE "q_product_count" (.op2 .byte (al 4) (av "q_counts_word")),
     .assign "q_pc" (aadd (av "q_pc") (al 5)),
     (spillPC d).toACode] := rfl

/-- The tail, decorations dropped. -/
theorem ma7PostPC_toACode (m : MA7) : toACodeL (ma7PostPC cfg len m) =
    [.ifNZ (.op2 .and (av "q_flags") (al 1)) [
       .assign "q_acc" (.op3 .mulmod
         (.load (av "q_cond_ptr") "data" (dIdx cfg len (m.cond.getD 0))) (av "q_acc") (av "r"))],
     .assign "q_top" (av "q_acc"), .assign "q_has_top" (al 1)] := rfl

end

end Midfall.Ir.Qvm
