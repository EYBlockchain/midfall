import Midfall.Ir.Helpers
import Midfall.Ir.Qvm.Instr

/-!
# Midfall.Ir.Qvm.Builder: the interpreter as annotated code

## Purpose
The quotient interpreter of `QuotientNumeratorBlock.yul` at the pin `33281c58` (this worktree's
`proofs/solidity-verifier/templates/partials/quotient_numerator/`), statement for statement, as
annotated code over the layout `qLayout` (six regions, `QCfg`): the registers (template
lines 94–170), the loop head (343–351), the arms of the modelled opcodes, the `default` arm
(1183–1185) and the epilogue (1191–1192). The key check and load of `VkLoading.yul` (lines 67–74)
come first; they read the key's address from the variable `vk`, bound outside the block
(`let vk := loadimmutable(…)`). Every annotation of an iteration comes from the payload, the
abstract state and the instruction; the erasure does not depend on them, so every iteration
erases to the same Yul (the loop's erasure condition).

## Main definitions
* `qLayout`, `qRom`: the layout and the read-only payload (named by the variable `vk`).
* `armPushMem` … `armModarith7`, `armFold`, `armNative`, `armIdent`, `qKeys`, `qArms`,
  `iterBody`: the switch and its arms.
* `qLoop`, `qKeyLoad`, `qPrologue`, `qEpilogue`, `qBlock`: the interpreter block.

## Differences from the template (deliberate, recorded for the report)
* The selector-bucket zeroing loop and the `y`-power table loop of the prologue (template lines
  112–129) and the generated inline computations (130–135) are not modelled: the buckets and the
  power table are inputs (meaningful at the block's start, `QPre`). Trace-build lines are omitted
  (`self.trace` off). The post-VM suffix (1201–1228) is not part of the block.
* Arms the deployed contract does not use are not printed (the template prints only arms in
  `op_usage`); all eleven arms the deployed contract has are.
* The generated bodies of the native arms are the parameter `nb : NK → List ACode`.
* `y` and the words the interpreter reads are one region `"data"`.

## Main statements
None: this file only builds annotated code.

## Proof strategy
None.

## Assumptions
None. The annotations carry no trust: the check verifies each.

## References
SPEC §7.1, PLAN §3 decision 47.
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm
open YulSemantics YulSemantics.EVM

/-! ### The layout -/

/-- The six regions, in order from `cfg.base`, for a program of `len` bytes. -/
def qRegion (cfg : QCfg) (len : Nat) (r : RegionName) : Region :=
  if r = "vk" then ⟨cfg.base, cfg.nrom len⟩
  else if r = "data" then ⟨cfg.dataAddr len, cfg.ndata⟩
  else if r = "spow" then ⟨cfg.spowAddr len, cfg.npow⟩
  else if r = "sel" then ⟨cfg.selAddr len, cfg.nsel⟩
  else if r = "numer" then ⟨cfg.numerAddr len, 1⟩
  else if r = "stack" then ⟨cfg.stackAddr len, cfg.nstack⟩
  else ⟨0, 0⟩

/-- The read-only payload of a program, loaded from the code at the address the variable `vk`
    holds. -/
def qRom (cfg : QCfg) (prog : List QInstr) : Rom := ⟨"vk", "vk", cfg.romBytes prog⟩

/-- **The layout** of the interpreter for `prog`. When the configuration does not fit below `2^32`
    every region is empty (`Qvm.wf` excludes this case; it only makes `bounded` provable). -/
def qLayout (cfg : QCfg) (prog : List QInstr) : Layout where
  region r := if cfg.endAddr (encodeProg prog).length < 2 ^ 32 then
    qRegion cfg (encodeProg prog).length r else ⟨0, 0⟩
  bounded r := by
    split
    · rename_i h
      simp only [qRegion, QCfg.endAddr, QCfg.stackAddr, QCfg.numerAddr, QCfg.selAddr,
        QCfg.spowAddr, QCfg.dataAddr] at h ⊢
      repeat' split
      all_goals (simp only; omega)
    · decide
  rom := some (qRom cfg prog)

/-! ### Annotations -/

section Ann
variable (cfg : QCfg) (len : Nat) (rb : List UInt8)

/-- The word annotation of a full-word read of program byte `k` (the payload's word there). -/
def wAt (k : Nat) : Nat := (wordFrom rb (32 * cfg.pre.length + k)).toNat

/-- The constant word `c`, as an annotation. -/
def cAt (c : Nat) : Nat := (cfg.const c).toNat

/-- The data slot of a pointer. -/
def dIdx (p : Nat) : Nat := (p - cfg.dataAddr len) / 32

end Ann

/-! ### The arms -/

section Arms
variable (cfg : QCfg) (len : Nat) (rb : List UInt8) (a : QAbs)

/-- `if q_has_top { mstore(q_sp, q_top) q_sp := add(q_sp, 0x20) }` (e.g. template 494–497). -/
def spill : ACode :=
  .ifNZ (av "q_has_top") [
    .store (av "q_sp") "stack" a.depth (av "q_top"),
    .assign "q_sp" (.op2 .add (av "q_sp") (al 0x20))]

/-- `push_mem_u16` (0x05, template 488–503). -/
def armPushMem (p : Nat) : List ACode := [
  .letE "q_ptr" (.rom (.top 2) (av "q_pc") p),
  .assign "q_pc" (.op2 .add (av "q_pc") (al 2)),
  spill a,
  .assign "q_top" (.load (av "q_ptr") "data" (dIdx cfg len p)),
  .assign "q_has_top" (al 1)]

/-- `add` (0x06, template 504–511). -/
def armAdd : List ACode := [
  .assign "q_sp" (.op2 .sub (av "q_sp") (al 0x20)),
  .assign "q_top" (.op3 .addmod (.load (av "q_sp") "stack" (a.depth - 1)) (av "q_top") (av "r"))]

/-- `neg` (0x08, template 522–527). -/
def armNeg : List ACode := [
  .assign "q_top" (.op3 .addmod (al 0) (.op2 .sub (av "r") (av "q_top")) (av "r"))]

/-- The constant-table read `mload(add(q_const_mptr, shl(5, qconst)))` of constant `c`. -/
def constRead (c : Nat) : AExpr :=
  .rom .word (.op2 .add (av "q_const_mptr") (.op2 .shl (al 5) (av "qconst"))) (cAt cfg c)

/-- `mul_const_u8` (0x0d, template 563–569). -/
def armMulConstU8 (c : Nat) : List ACode := [
  .letE "qconst" (.rom .byte0 (av "q_pc") c),
  .assign "q_pc" (.op2 .add (av "q_pc") (al 1)),
  .assign "q_top" (.op3 .mulmod (av "q_top") (constRead cfg c) (av "r"))]

/-- `add_mem_u16` (0x10, `o = addmod`, template 592–599) and `mul_mem_u16` (0x11,
    `o = mulmod`, template 602–608). -/
def armMemU16 (o : Op3) (p : Nat) : List ACode := [
  .letE "q_ptr" (.rom (.top 2) (av "q_pc") p),
  .assign "q_pc" (.op2 .add (av "q_pc") (al 2)),
  .assign "q_top" (.op3 o (av "q_top") (.load (av "q_ptr") "data" (dIdx cfg len p)) (av "r"))]

/-- `fold_selector` (0x0b, template 1148–1181), bucket `idx`, power `gap`: `shr(232, …)` of the
    program gives the three operand bytes; the main accumulator is multiplied by `y`; the bucket is
    multiplied by the power word `gap` (unless `gap` is `0`), then gains the top. -/
def armFold (idx gap : Nat) : List ACode := [
  .letE "q_selector_payload" (.rom (.top 3) (av "q_pc") (idx * 65536 + gap)),
  .assign "q_pc" (.op2 .add (av "q_pc") (al 3)),
  .letE "q_sel_idx" (.op2 .shr (al 16) (av "q_selector_payload")),
  .letE "q_sel_gap" (.op2 .and (av "q_selector_payload") (al 0xffff)),
  .letE "q_eval" (av "q_top"),
  .assign "q_has_top" (al 0),
  .store (al (cfg.numerAddr len)) "numer" 0
    (.op3 .mulmod (.load (al (cfg.numerAddr len)) "numer" 0) (av "y") (av "r")),
  .letE "q_target_ptr" (.op2 .add (al (cfg.selAddr len)) (.op2 .shl (al 5) (av "q_sel_idx"))),
  .letE "q_sel_acc" (.load (av "q_target_ptr") "sel" idx),
  .ifNZ (av "q_sel_gap") [
    .assign "q_sel_acc" (.op3 .mulmod (av "q_sel_acc")
      (.load (.op2 .add (al (cfg.spowAddr len)) (.op2 .shl (al 5) (av "q_sel_gap"))) "spow" gap)
      (av "r"))],
  .store (av "q_target_ptr") "sel" idx (.op3 .addmod (av "q_sel_acc") (av "q_eval") (av "r"))]

/-- The reset of the native arms (e.g. template 1063–1071). -/
def natReset : List ACode :=
  [.assign "q_top" (al 0), .assign "q_has_top" (al 0), .assign "q_sp" (al (cfg.stackAddr len))]

/-- `native_permutation` (0x19, template 1053–1079) and `native_lookup` (0x1f, template 1080–1105):
    reset the stack, then the generated body. -/
def armNative (nb : List ACode) : List ACode := natReset cfg len ++ nb

/-- `native_identity` (0x1b, template 1106–1127), identity `k`: read the index, reset the stack,
    dispatch on the index to the generated body, `default { revert(0, 0) }`. -/
def armIdent (nb : NK → List ACode) (k : Nat) : List ACode :=
  [.letE "q_native_idx" (.rom (.top 2) (av "q_pc") k),
   .assign "q_pc" (.op2 .add (av "q_pc") (al 2))] ++ natReset cfg len ++
  [.switch (av "q_native_idx") cfg.nident (fun j => j)
    (fun j => if j < cfg.nident then nb (.ident j) else [.revert0])]

end Arms

/-! ### `modarith7` -/

section Ma7
variable (cfg : QCfg) (len : Nat) (rb : List UInt8)

/-- A counted loop `for { let i := 0 } lt(i, bound) { i := add(i, 1) } { body }`. -/
def cloop (n : Nat) (i : String) (bound : AExpr) (body : Nat → List ACode) : ACode :=
  .forN n [.letE i (al 0)] (.op2 .lt (av i) bound)
    (fun _ => [.assign i (.op2 .add (av i) (al 1))]) body

/-- `q_acc := addmod(q_acc, t, r)`. -/
def accAdd (t : AExpr) : ACode := .assign "q_acc" (.op3 .addmod (av "q_acc") t (av "r"))

/-- One three-byte term read: `let q_word := mload(q_pc)`, `let qconst := byte(0, q_word)`,
    `let ptr := and(shr(232, q_word), 0xffff)`, `q_pc := add(q_pc, 3)` (template 943–946,
    966–969, 1009–1012), the word read at program byte `k`. -/
def term3Read (k : Nat) (ptr : String) : List ACode := [
  .letE "q_word" (.rom .word (av "q_pc") (wAt cfg rb k)),
  .letE "qconst" (.op2 .byte (al 0) (av "q_word")),
  .letE ptr (.op2 .and (.op2 .shr (al 232) (av "q_word")) (al 0xffff)),
  .assign "q_pc" (.op2 .add (av "q_pc") (al 3))]

/-- **The `LIN7` group** (template 940–955): `nlin` blocks of seven limbs, limb `(b, i)` at program
    byte `k0 + 21 b + 3 i`. -/
def linGroup (k0 : Nat) (lin : List (List (Nat × Nat))) : ACode :=
  cloop lin.length "q_lin_block" (av "q_lin_count") fun b =>
    [cloop 7 "q_i" (al 7) fun i =>
      let t := (lin.getD b []).getD i (0, 0)
      term3Read cfg rb (k0 + 21 * b + 3 * i) "q_ptr" ++
      [accAdd (.op3 .mulmod (constRead cfg t.1) (.load (av "q_ptr") "data" (dIdx cfg len t.2))
        (av "r"))]]

/-- **The `BILIN7_ROW` group** (template 957–980). -/
def rowGroup (k0 : Nat) (rows : List (Nat × List (Nat × Nat))) : ACode :=
  cloop rows.length "q_row_block" (av "q_row_count") fun b =>
    let r := rows.getD b (0, [])
    [.letE "q_lhs" (.rom (.top 2) (av "q_pc") r.1),
     .assign "q_pc" (.op2 .add (av "q_pc") (al 2)),
     .letE "q_lhs_value" (.load (av "q_lhs") "data" (dIdx cfg len r.1)),
     cloop 7 "q_i" (al 7) fun i =>
      let t := r.2.getD i (0, 0)
      term3Read cfg rb (k0 + 23 * b + 2 + 3 * i) "q_rhs" ++
      [accAdd (.op3 .mulmod (.op3 .mulmod (av "q_lhs_value")
          (.load (av "q_rhs") "data" (dIdx cfg len t.2)) (av "r"))
        (constRead cfg t.1) (av "r"))]]

/-- **The `BILIN7_PAIRWISE` group** (template 982–1005). -/
def pairGroup (k0 : Nat) (pairs : List (Nat × Nat × List Nat)) : ACode :=
  cloop pairs.length "q_pair_block" (av "q_pairwise_count") fun b =>
    let q := pairs.getD b (0, 0, [])
    [.letE "q_pair_word" (.rom .word (av "q_pc") (wAt cfg rb (k0 + 17 * b))),
     .letE "q_lhs_base" (.op2 .shr (al 240) (av "q_pair_word")),
     .letE "q_rhs_base" (.op2 .and (.op2 .shr (al 224) (av "q_pair_word")) (al 0xffff)),
     .assign "q_pc" (.op2 .add (av "q_pc") (al 4)),
     .letE "q_coeff_pc" (av "q_pc"),
     .assign "q_pc" (.op2 .add (av "q_pc") (al 13)),
     cloop 7 "q_i" (al 7) fun i =>
      [.letE "q_lhs_value" (.load (.op2 .add (av "q_lhs_base") (.op2 .shl (al 5) (av "q_i")))
          "data" (dIdx cfg len q.1 + i)),
       cloop 7 "q_j" (al 7) fun j =>
        let c := q.2.2.getD (i + j) 0
        [.letE "qconst" (.rom .byte0 (.op2 .add (av "q_coeff_pc") (.op2 .add (av "q_i")
            (av "q_j"))) c),
         accAdd (.op3 .mulmod (.op3 .mulmod (av "q_lhs_value")
            (.load (.op2 .add (av "q_rhs_base") (.op2 .shl (al 5) (av "q_j"))) "data"
              (dIdx cfg len q.2.1 + j)) (av "r"))
          (constRead cfg c) (av "r"))]]]

/-- **The extra linear terms** (template 1007–1018). -/
def memGroup (k0 : Nat) (mems : List (Nat × Nat)) : ACode :=
  cloop mems.length "q_mem_block" (av "q_mem_count") fun b =>
    let t := mems.getD b (0, 0)
    term3Read cfg rb (k0 + 3 * b) "q_ptr" ++
    [accAdd (.op3 .mulmod (constRead cfg t.1) (.load (av "q_ptr") "data" (dIdx cfg len t.2))
      (av "r"))]

/-- **The extra product terms** (template 1020–1036). -/
def prodGroup (k0 : Nat) (prods : List (Nat × Nat × Nat)) : ACode :=
  cloop prods.length "q_product_block" (av "q_product_count") fun b =>
    let t := prods.getD b (0, 0, 0)
    [.letE "q_word" (.rom .word (av "q_pc") (wAt cfg rb (k0 + 5 * b))),
     .letE "qconst" (.op2 .byte (al 0) (av "q_word")),
     .letE "q_lhs" (.op2 .and (.op2 .shr (al 232) (av "q_word")) (al 0xffff)),
     .letE "q_rhs" (.op2 .and (.op2 .shr (al 216) (av "q_word")) (al 0xffff)),
     .assign "q_pc" (.op2 .add (av "q_pc") (al 5)),
     accAdd (.op3 .mulmod (.op3 .mulmod (.load (av "q_lhs") "data" (dIdx cfg len t.2.1))
        (.load (av "q_rhs") "data" (dIdx cfg len t.2.2)) (av "r"))
      (constRead cfg t.1) (av "r"))]

/-- Program byte of the counts word of a `modarith7` whose opcode is at byte `o`. -/
def MA7.kCounts (m : MA7) (o : Nat) : Nat :=
  o + 2 + (if m.cond.isSome then 2 else 0) + (if m.seed.isSome then 1 else 0)

/-- Program bytes of `modarith7`'s groups, opcode at byte `o`: counts, `LIN7`, rows, pairs,
    extra linear terms, extra products. -/
def MA7.kLin (m : MA7) (o : Nat) : Nat := m.kCounts o + 5
/-- See `MA7.kLin`. -/
def MA7.kRow (m : MA7) (o : Nat) : Nat := m.kLin o + 21 * m.lin.length
/-- See `MA7.kLin`. -/
def MA7.kPair (m : MA7) (o : Nat) : Nat := m.kRow o + 23 * m.rows.length
/-- See `MA7.kLin`. -/
def MA7.kMem (m : MA7) (o : Nat) : Nat := m.kPair o + 17 * m.pairs.length
/-- See `MA7.kLin`. -/
def MA7.kProd (m : MA7) (o : Nat) : Nat := m.kMem o + 3 * m.mems.length

/-- `modarith7`'s header (template 904–938): flags, the optional condition pointer and seed, the
    five counts from one full-word read, the spill. -/
def ma7Pre (o sd : Nat) (m : MA7) : List ACode :=
  [.letE "q_flags" (.rom .byte0 (av "q_pc") m.flags),
   .assign "q_pc" (.op2 .add (av "q_pc") (al 1)),
   .letE "q_cond_ptr" (al 0),
   .ifNZ (.op2 .and (av "q_flags") (al 0x01)) [
     .assign "q_cond_ptr" (.rom (.top 2) (av "q_pc") (m.cond.getD 0)),
     .assign "q_pc" (.op2 .add (av "q_pc") (al 2))],
   .letE "q_acc" (al 0),
   .ifNZ (.op2 .and (av "q_flags") (al 0x02)) [
     .letE "qconst" (.rom .byte0 (av "q_pc") (m.seed.getD 0)),
     .assign "q_pc" (.op2 .add (av "q_pc") (al 1)),
     .assign "q_acc" (constRead cfg (m.seed.getD 0))],
   .letE "q_counts_word" (.rom .word (av "q_pc") (wAt cfg rb (m.kCounts o))),
   .letE "q_lin_count" (.op2 .byte (al 0) (av "q_counts_word")),
   .letE "q_row_count" (.op2 .byte (al 1) (av "q_counts_word")),
   .letE "q_pairwise_count" (.op2 .byte (al 2) (av "q_counts_word")),
   .letE "q_mem_count" (.op2 .byte (al 3) (av "q_counts_word")),
   .letE "q_product_count" (.op2 .byte (al 4) (av "q_counts_word")),
   .assign "q_pc" (.op2 .add (av "q_pc") (al 5)),
   .ifNZ (av "q_has_top") [
     .store (av "q_sp") "stack" sd (av "q_top"),
     .assign "q_sp" (.op2 .add (av "q_sp") (al 0x20))]]

/-- **`modarith7`'s five groups** (template 940–1036), opcode at program byte `o`. -/
def ma7Groups (o : Nat) (m : MA7) : List ACode :=
  [linGroup cfg len rb (m.kLin o) m.lin,
   rowGroup cfg len rb (m.kRow o) m.rows,
   pairGroup cfg len rb (m.kPair o) m.pairs,
   memGroup cfg len rb (m.kMem o) m.mems,
   prodGroup cfg len rb (m.kProd o) m.prods]

/-- `modarith7`'s tail (template 1038–1051): the optional condition, the push. -/
def ma7Post (m : MA7) : List ACode :=
  [.ifNZ (.op2 .and (av "q_flags") (al 0x01)) [
     .assign "q_acc" (.op3 .mulmod (.load (av "q_cond_ptr") "data" (dIdx cfg len (m.cond.getD 0)))
       (av "q_acc") (av "r"))],
   .assign "q_top" (av "q_acc"),
   .assign "q_has_top" (al 1)]

/-- **`modarith7`** (0x21, template 889–1052), opcode at program byte `o`, spilling to stack word
    `sd`: the header, the groups, the tail. -/
def armModarith7 (o sd : Nat) (m : MA7) : List ACode :=
  ma7Pre cfg rb o sd m ++ ma7Groups cfg len rb o m ++ ma7Post cfg len m

end Ma7

/-! ### The switch -/

section Switch
variable (cfg : QCfg) (len : Nat) (rb : List UInt8) (nb : NK → List ACode)

/-- The case values, in the template's order. -/
def qKeys : Nat → Nat
  | 0 => 0x05 | 1 => 0x06 | 2 => 0x08 | 3 => 0x0d | 4 => 0x10 | 5 => 0x11 | 6 => 0x21 | 7 => 0x19
  | 8 => 0x1f | 9 => 0x1b | 10 => 0x0b | _ => 0

/-- The identity's index, for the annotation of `native_identity`'s arm. -/
def identArg : QInstr → Nat
  | .native (.ident k) => k
  | _ => 0

/-- The bucket and the power, for the annotation of `fold_selector`'s arm. -/
def foldArgs : QInstr → Nat × Nat
  | .foldSelector idx gap => (idx, gap)
  | _ => (0, 0)

/-- **The arms of an iteration** at abstract state `a`, instruction `i`: the selected arm is
    annotated from `i`, the others carry default annotations (they are never checked); arm 11
    is `default { revert(0, 0) }`. -/
def qArms (a : QAbs) (i : QInstr) : Nat → List ACode
  | 0 => armPushMem cfg len a (match i with | .pushMem p => p | _ => 0)
  | 1 => armAdd a
  | 2 => armNeg
  | 3 => armMulConstU8 cfg (match i with | .mulConstU8 c => c | _ => 0)
  | 4 => armMemU16 cfg len .addmod (match i with | .addMemU16 p => p | _ => 0)
  | 5 => armMemU16 cfg len .mulmod (match i with | .mulMemU16 p => p | _ => 0)
  | 6 => armModarith7 cfg len rb a.off a.depth
      (match i with | .modarith7 m => m | _ => ⟨none, none, [], [], [], [], []⟩)
  | 7 => armNative cfg len (nb .perm)
  | 8 => armNative cfg len (nb .lookup)
  | 9 => armIdent cfg len nb (identArg i)
  | 10 => armFold cfg len (foldArgs i).1 (foldArgs i).2
  | _ => [.revert0]

/-- **One iteration** (template 343–351): fetch the opcode, advance, dispatch. -/
def iterBody (a : QAbs) (i : QInstr) : List ACode := [
  .letE "q_op" (.rom .byte0 (av "q_pc") i.op),
  .assign "q_pc" (.op2 .add (av "q_pc") (al 1)),
  .switch (av "q_op") 11 qKeys (qArms cfg len rb nb a i)]

end Switch

/-! ### The block -/

/-- The interpreter loop: `for { } lt(q_pc, q_end) { } { … }`, one iteration per instruction. -/
def qLoop (cfg : QCfg) (prog : List QInstr) (nb : NK → List ACode) : ACode :=
  .forN prog.length [] (.op2 .lt (av "q_pc") (av "q_end")) (fun _ => [])
    (fun j => iterBody cfg (encodeProg prog).length (cfg.romBytes prog) nb (absAt prog j)
      (prog.getD j .neg))

/-- **The key check and load** (`VkLoading.yul` 67–74): the code at the address `vk` holds must
    have the expected length and hash, then its payload is copied to the read-only region. -/
def qKeyLoad (cfg : QCfg) (prog : List QInstr) (hash : Nat) : List ACode := [
  .ifNZ (.op1 .iszero (.op2 .and
    (.op2 .eq (.ext .size (av "vk")) (al ((cfg.romBytes prog).length + 1)))
    (.op2 .eq (.ext .hash (av "vk")) (al hash)))) [.revert0],
  .codeCopy (av "vk") (al cfg.base) (cfg.nrom (encodeProg prog).length)]

/-- The registers (template 94–170, without the selector loops and inline computations). -/
def qPrologue (cfg : QCfg) (prog : List QInstr) : List ACode :=
  let len := (encodeProg prog).length
  [.letE "y" (.load (al (cfg.dataAddr len + 32 * cfg.yIdx)) "data" cfg.yIdx),
   .letE "q_const_mptr" (al cfg.constAddr),
   .letE "q_program_mptr" (al cfg.progAddr),
   .store (al (cfg.numerAddr len)) "numer" 0 (al 0),
   .letE "q_pc" (av "q_program_mptr"),
   .letE "q_end" (.op2 .add (av "q_program_mptr") (al len)),
   .letE "q_sp" (al (cfg.stackAddr len)),
   .letE "q_top" (al 0),
   .letE "q_has_top" (al 0)]

/-- The epilogue (template 1191–1192). -/
def qEpilogue : List ACode := [
  .ifNZ (.op1 .iszero (.op2 .eq (av "q_pc") (av "q_end"))) [.revert0],
  .ifNZ (av "q_has_top") [.revert0]]

/-- **The interpreter block**: key check and load, registers, loop, epilogue. -/
def qBlock (cfg : QCfg) (prog : List QInstr) (hash : Nat) (nb : NK → List ACode) :
    List ACode :=
  qKeyLoad cfg prog hash ++ qPrologue cfg prog ++ [qLoop cfg prog nb] ++ qEpilogue

end Midfall.Ir.Qvm
