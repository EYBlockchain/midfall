import Midfall.Ir.Layout

/-!
# Midfall.Ir.Qvm.Instr: the quotient interpreter's instructions and their static discipline

## Purpose
The quotient interpreter's instruction set (PLAN §3 decisions 47 and 65), its byte encoding, and the
Boolean well-formedness `Qvm.wf` that the acceptance theorem rests on. The set is eighteen of the
Rust's instructions (`QUOTIENT_OPCODE_TABLE`, `src/lowering/quotient_numerator/vm/mod.rs` of
`proofs/solidity-verifier` at the pin `33281c58`). Layer 2 (`Ir`) of SPEC §5.3.

The deployed Nightfall program uses eleven: `push_mem_u16` (0x05), `add` (0x06), `neg` (0x08),
`fold_selector` (0x0b), `mul_const_u8` (0x0d), `add_mem_u16` (0x10), `mul_mem_u16` (0x11),
`modarith7` (0x21), and the frames of the three native arms `native_permutation` (0x19),
`native_identity` (0x1b, a `u16` index and an inner switch) and `native_lookup` (0x1f), whose
generated bodies are a parameter of the builder. Other recorded circuits use seven more: `mul`
(0x07), `push_const_u8` (0x09), `add_const_u8` (0x0c), `add_mul_const_u8_mem_u16` (0x13),
`add_mul_mem_mem` (0x14), `run_add_mul_mem_mem_const_u8` (0x15) and `lin7` (0x1c).

The acceptance theorem is stated stepwise: an abstract machine state `QAbs` (byte offset of the
pc, spilled stack depth, whether `q_top` is live), its transition `stepAbs`, and a per-instruction
Boolean `wfStep`. `Qvm.wf` is the fold of `wfStep` along `stepAbs`, plus the configuration's
layout facts and the epilogue's end condition; nothing else. The template has no run-time stack
guards: the stack discipline is entirely `wfStep`'s.

## Main definitions
* `MA7`, `MA7.encode`: the operands of `modarith7` and their bytes.
* `NK`: which native arm.
* `QInstr`, `QInstr.op`, `QInstr.encode`, `encodeProg`: instructions and bytes (big-endian
  operands, as the Rust `QuotientProgramBuilder`).
* `QCfg`: the generator-time data around the program (constant table, region sizes, the tail of
  the key payload after the program).
* `QCfg.romBytes`: the key's payload; `QCfg.constAddr`, `progAddr`, `dataAddr`, …: where the
  regions of memory start.
* `QAbs`, `stepAbs`, `absAt`: the abstract state and its run along a program.
* `QCfg.ok`, `wfStep`, `wfFrom`, `Qvm.wf`: the well-formedness, decided.

## Main statements
* `absAt_succ`, `absAt_off`: the abstract run, and its offset is the encoded prefix's length.
* `wfFrom_iff`: `wfFrom` is `wfStep` at every index, and the end condition.
* `depth_le`, `off_le`, `off_end`: along a well-formed program the spill depth stays within the
  stack, every instruction ends inside the encoding, the run ends at its length.

## Proof strategy
Induction on the program, with the abstract run's start state generalized.

## Assumptions
None.

## Not covered
The instructions that no recorded circuit of version 1 uses: among them `fold_main` (0x0a), which
only `ethereum-signature` has, the forms with wide operands, and `modarith7`'s pairwise group
(encoded here, refused by `wfStep`, see `MA7.proved`).

## References
Rust `validate_quotient_program` (stack discipline), `validate_quotient_program_operands`
(constant slots, pointers). Template `QuotientNumeratorBlock.yul` at the pin, lines 486–607
(the small arms), 632–683 (0x13 to 0x15), 771–801 (`lin7`), 888–1045 (`modarith7`), 1048–1126
(the native arms), 1147–1180 (`fold_selector`). SPEC §7.1, §18.10.
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm
open YulSemantics YulSemantics.EVM

/-- A `u16` operand, big-endian. -/
def u16 (v : Nat) : List UInt8 := [UInt8.ofNat (v / 256), UInt8.ofNat v]

/-- A three-byte term: a `u8` constant index, then a `u16` pointer. -/
def term3 (c p : Nat) : List UInt8 := UInt8.ofNat c :: u16 p

/-- **The operands of `modarith7`** (template lines 888–1045): an optional gate condition pointer
    (flag bit 0), an optional constant seed (flag bit 1), and five lists of terms, each a counted
    block group of the template. -/
structure MA7 where
  /-- Flag bit 0: the `u16` pointer of the condition word that multiplies the whole sum. -/
  cond  : Option Nat
  /-- Flag bit 1: the `u8` constant index of the seed. -/
  seed  : Option Nat
  /-- `LIN7` blocks: seven (constant index, pointer) terms each. -/
  lin   : List (List (Nat × Nat))
  /-- `BILIN7_ROW` blocks: a left pointer and seven (constant index, right pointer) terms. -/
  rows  : List (Nat × List (Nat × Nat))
  /-- `BILIN7_PAIRWISE` blocks: left and right base pointers, thirteen constant indices. -/
  pairs : List (Nat × Nat × List Nat)
  /-- Extra linear terms: (constant index, pointer). -/
  mems  : List (Nat × Nat)
  /-- Extra product terms: (constant index, left pointer, right pointer). -/
  prods : List (Nat × Nat × Nat)
  deriving DecidableEq, Repr

/-- The flags byte: bit 0 for the condition, bit 1 for the seed. -/
def MA7.flags (m : MA7) : Nat :=
  (if m.cond.isSome then 1 else 0) + (if m.seed.isSome then 2 else 0)

/-- The header: flags, the optional operands, the five counts. -/
def MA7.head (m : MA7) : List UInt8 :=
  UInt8.ofNat m.flags :: ((match m.cond with | some p => u16 p | none => []) ++
    (match m.seed with | some c => [UInt8.ofNat c] | none => []) ++
    [UInt8.ofNat m.lin.length, UInt8.ofNat m.rows.length, UInt8.ofNat m.pairs.length,
      UInt8.ofNat m.mems.length, UInt8.ofNat m.prods.length])

/-- The bytes of one `LIN7` block. -/
def linBytes (b : List (Nat × Nat)) : List UInt8 := b.flatMap fun t => term3 t.1 t.2

/-- **The bytes of `modarith7`'s operands**: header, then the five block groups in order. -/
def MA7.encode (m : MA7) : List UInt8 :=
  m.head ++ m.lin.flatMap linBytes ++
    m.rows.flatMap (fun r => u16 r.1 ++ linBytes r.2) ++
    m.pairs.flatMap (fun q => u16 q.1 ++ u16 q.2.1 ++ q.2.2.map UInt8.ofNat) ++
    m.mems.flatMap (fun t => term3 t.1 t.2) ++
    m.prods.flatMap (fun t => UInt8.ofNat t.1 :: (u16 t.2.1 ++ u16 t.2.2))

/-- **A native arm**: generated code run at one program position (opcodes 0x19, 0x1f, 0x1b). -/
inductive NK
  /-- `native_permutation` [0x19]. -/
  | perm
  /-- `native_lookup` [0x1f]. -/
  | lookup
  /-- `native_identity` [0x1b]: the generated identity number `k` (`u16`), selected by an inner
      switch. -/
  | ident (k : Nat)
  deriving DecidableEq, Repr

/-- The opcode byte of a native arm. -/
def NK.op : NK → Nat
  | .perm => 0x19 | .lookup => 0x1f | .ident _ => 0x1b

/-- The operand bytes of a native arm: the identity's index, or none. -/
def NK.args : NK → List UInt8
  | .ident k => u16 k
  | _ => []

/-- The operand width of a native arm. -/
def NK.width : NK → Nat
  | .ident _ => 2
  | _ => 0

/-- The interpreter's instructions, and the native frames (Rust opcode in brackets). -/
inductive QInstr
  /-- `push_mem_u16` [0x05]: push the memory word at byte address `p` (`u16`). -/
  | pushMem (p : Nat)
  /-- `add` [0x06]: pop one spilled word and add it to the top, mod `r`. -/
  | add
  /-- `mul` [0x07]: pop one spilled word and multiply the top by it, mod `r`. -/
  | mul
  /-- `neg` [0x08]: negate the top, mod `r`. -/
  | neg
  /-- `push_const_u8` [0x09]: push constant `c` (`u8` index). -/
  | pushConstU8 (c : Nat)
  /-- `add_const_u8` [0x0c]: add constant `c` to the top. -/
  | addConstU8 (c : Nat)
  /-- `mul_const_u8` [0x0d]: multiply the top by constant `c` (`u8` index). -/
  | mulConstU8 (c : Nat)
  /-- `add_mem_u16` [0x10]: add the memory word at `p` to the top. -/
  | addMemU16 (p : Nat)
  /-- `mul_mem_u16` [0x11]: multiply the top by the memory word at `p`. -/
  | mulMemU16 (p : Nat)
  /-- `add_mul_const_u8_mem_u16` [0x13]: add to the top constant `c` times the word at `p`. -/
  | addConstMem (p c : Nat)
  /-- `add_mul_mem_mem` [0x14]: add to the top the word at `p` times the word at `q`. -/
  | addProd (p q : Nat)
  /-- `run_add_mul_mem_mem_const_u8` [0x15]: for each `(p, q, c)` of a list, add to the top the word
      at `p` times the word at `q` times constant `c`. -/
  | runProdConst (ts : List (Nat × Nat × Nat))
  /-- `lin7` [0x1c]: push the sum of seven terms (constant, address). -/
  | lin7 (ts : List (Nat × Nat))
  /-- `modarith7` [0x21]: push one fused affine seven-limb identity value. -/
  | modarith7 (m : MA7)
  /-- `fold_selector` [0x0b]: consume the top into selector bucket `idx` (`u8`), after advancing
      that bucket by the `y`-power number `gap` (`u16`; `0`: no advance), and multiply the main
      accumulator by `y`. -/
  | foldSelector (idx gap : Nat)
  /-- A native arm [0x19, 0x1f, 0x1b]: reset the stack, run the generated body. -/
  | native (n : NK)
  deriving DecidableEq, Repr

/-- The opcode byte (Rust `Q_OP_*`). -/
def QInstr.op : QInstr → Nat
  | .pushMem _ => 0x05 | .add => 0x06 | .mul => 0x07 | .neg => 0x08 | .pushConstU8 _ => 0x09
  | .addConstU8 _ => 0x0c | .mulConstU8 _ => 0x0d
  | .addMemU16 _ => 0x10 | .mulMemU16 _ => 0x11 | .addConstMem _ _ => 0x13
  | .addProd _ _ => 0x14 | .runProdConst _ => 0x15 | .lin7 _ => 0x1c | .modarith7 _ => 0x21
  | .foldSelector _ _ => 0x0b | .native n => n.op

/-- The bytes of one term of `runProdConst`: two pointers, then the constant's index. -/
def prodItem (t : Nat × Nat × Nat) : List UInt8 := u16 t.1 ++ u16 t.2.1 ++ [UInt8.ofNat t.2.2]

/-- **The encoding** of one instruction: the opcode, then its operands big-endian. -/
def QInstr.encode : QInstr → List UInt8
  | .pushMem p => UInt8.ofNat 0x05 :: u16 p
  | .pushConstU8 c => [UInt8.ofNat 0x09, UInt8.ofNat c]
  | .addConstU8 c => [UInt8.ofNat 0x0c, UInt8.ofNat c]
  | .mulConstU8 c => [UInt8.ofNat 0x0d, UInt8.ofNat c]
  | .addMemU16 p => UInt8.ofNat 0x10 :: u16 p
  | .mulMemU16 p => UInt8.ofNat 0x11 :: u16 p
  | .addConstMem p c => UInt8.ofNat 0x13 :: (u16 p ++ [UInt8.ofNat c])
  | .addProd p q => UInt8.ofNat 0x14 :: (u16 p ++ u16 q)
  | .runProdConst ts => UInt8.ofNat 0x15 :: (u16 ts.length ++ ts.flatMap prodItem)
  | .lin7 ts => UInt8.ofNat 0x1c :: linBytes ts
  | .modarith7 m => UInt8.ofNat 0x21 :: m.encode
  | .foldSelector idx gap => UInt8.ofNat 0x0b :: UInt8.ofNat idx :: u16 gap
  | .native n => UInt8.ofNat n.op :: n.args
  | i => [UInt8.ofNat i.op]

/-- The encoded length of an instruction. -/
def QInstr.size : QInstr → Nat
  | .pushMem _ | .addMemU16 _ | .mulMemU16 _ => 3
  | .pushConstU8 _ | .addConstU8 _ | .mulConstU8 _ => 2
  | .modarith7 m => m.encode.length + 1
  | .foldSelector _ _ | .addConstMem _ _ => 4
  | .addProd _ _ => 5
  | .runProdConst ts => (ts.flatMap prodItem).length + 3
  | .lin7 ts => (linBytes ts).length + 1
  | .native n => n.width + 1
  | _ => 1

/-- The encoding of a program: the instructions' bytes, in order. -/
def encodeProg (prog : List QInstr) : List UInt8 := prog.flatMap QInstr.encode

/-- **The configuration**: what the generator fixes around the program. Memory is six regions laid
    out from `base` in the deployed contract's order: the read-only key payload (`"vk"`: the words
    `pre` — a header, then from word `chead` the constant table —, the program zero-padded to whole
    words, then the payload's tail — in the deployed key, the commitments), the words the program
    may read (`"data"`, which also holds `y` at word `yIdx`), the selector buckets (`"sel"`), the
    main accumulator (`"numer"`), `ngap` words the block never uses (the trace id's word in the
    deployed layout), the selector `y`-powers (`"spow"`), and the spill stack (`"stack"`). The
    key's address is not a field: it is the value of the variable `vk`, bound outside the block. -/
structure QCfg where
  /-- Byte address of the first region. -/
  base   : Nat
  /-- The payload's words before the program: the header, then the constant table. -/
  pre    : List U256
  /-- Words of the header (`q_const_mptr` points one past it). -/
  chead  : Nat
  /-- Words of the data region. -/
  ndata  : Nat
  /-- Index of `y` in the data region (`Y_MPTR`). -/
  yIdx   : Nat
  /-- Number of selector buckets. -/
  nsel   : Nat
  /-- Words the block never uses, between the accumulator and the power table. -/
  ngap   : Nat
  /-- Words of the selector power table (word `0` is never written nor read). -/
  npow   : Nat
  /-- Words of the spill stack. -/
  nstack : Nat
  /-- The payload's bytes after the padded program (whole words; the commitments). -/
  tail   : Array UInt8
  /-- Number of generated native identities (the cases of `native_identity`'s inner switch). -/
  nident : Nat
  deriving Repr

/-- Words of the read-only region for a program of `len` bytes: the words before the program, the
    program rounded up to whole words, the tail. -/
def QCfg.nrom (cfg : QCfg) (len : Nat) : Nat :=
  cfg.pre.length + (len + 31) / 32 + cfg.tail.size / 32

/-- The read-only payload: the words before the program, the program, zero padding to a word, the
    tail. -/
def QCfg.romBytes (cfg : QCfg) (prog : List QInstr) : List UInt8 :=
  cfg.pre.flatMap Bytes.wordBytes ++ encodeProg prog ++
    List.replicate (32 * (((encodeProg prog).length + 31) / 32) - (encodeProg prog).length) 0 ++
    cfg.tail.toList

/-- Byte address of the constant table (`q_const_mptr`). -/
def QCfg.constAddr (cfg : QCfg) : Nat := cfg.base + 32 * cfg.chead

/-- The constant number `c` (`0` out of range). -/
def QCfg.const (cfg : QCfg) (c : Nat) : U256 := cfg.pre.getD (cfg.chead + c) 0

/-- Byte address of the program (`q_program_mptr`). -/
def QCfg.progAddr (cfg : QCfg) : Nat := cfg.base + 32 * cfg.pre.length

/-- Base addresses of the other regions (in order after the read-only one). -/
def QCfg.dataAddr (cfg : QCfg) (len : Nat) : Nat := cfg.base + 32 * cfg.nrom len
/-- See `dataAddr`. -/
def QCfg.selAddr (cfg : QCfg) (len : Nat) : Nat := cfg.dataAddr len + 32 * cfg.ndata
/-- See `dataAddr`. -/
def QCfg.numerAddr (cfg : QCfg) (len : Nat) : Nat := cfg.selAddr len + 32 * cfg.nsel
/-- See `dataAddr`. -/
def QCfg.spowAddr (cfg : QCfg) (len : Nat) : Nat := cfg.numerAddr len + 32 * (1 + cfg.ngap)
/-- See `dataAddr`. -/
def QCfg.stackAddr (cfg : QCfg) (len : Nat) : Nat := cfg.spowAddr len + 32 * cfg.npow
/-- One past the last byte of the layout. -/
def QCfg.endAddr (cfg : QCfg) (len : Nat) : Nat := cfg.stackAddr len + 32 * cfg.nstack

/-- **The abstract interpreter state** at the head of an iteration: the pc's byte offset in the
    program, the number of spilled words (`q_sp = stack + 32 · depth`), whether `q_top` is live. -/
structure QAbs where
  /-- Byte offset of `q_pc` from `q_program_mptr`. -/
  off   : Nat
  /-- Spilled words. -/
  depth : Nat
  /-- `q_has_top`. -/
  top   : Bool
  deriving DecidableEq, Repr

/-- The abstract state before the first instruction. -/
def QAbs.init : QAbs := ⟨0, 0, false⟩

/-- The depth after a push: a live top is spilled. -/
def QAbs.pushD (a : QAbs) : Nat := a.depth + (if a.top then 1 else 0)

/-- **The abstract transition** of one instruction (the template's effect on `q_pc`, `q_sp`,
    `q_has_top`). A push (`push_mem_u16`, `push_const_u8`, `modarith7`) spills a live top; `add` and
    `mul` pop;
    `fold_selector` consumes the top; the native arms reset the stack. -/
def stepAbs (a : QAbs) (i : QInstr) : QAbs :=
  match i with
  | .pushMem _ | .pushConstU8 _ | .lin7 _ | .modarith7 _ => ⟨a.off + i.size, a.pushD, true⟩
  | .add | .mul => ⟨a.off + 1, a.depth - 1, true⟩
  | .neg | .addConstU8 _ | .mulConstU8 _ | .addMemU16 _ | .mulMemU16 _ | .addConstMem _ _
  | .addProd _ _ | .runProdConst _ =>
      ⟨a.off + i.size, a.depth, a.top⟩
  | .foldSelector _ _ => ⟨a.off + 4, a.depth, false⟩
  | .native n => ⟨a.off + (n.width + 1), 0, false⟩

/-- The abstract state before instruction `j`. -/
def absAt (prog : List QInstr) (j : Nat) : QAbs := (prog.take j).foldl stepAbs QAbs.init

/-- A `u16` pointer to a word of the data region. -/
def QCfg.dptr (cfg : QCfg) (len p : Nat) : Bool :=
  decide (p < 65536) && decide (cfg.dataAddr len ≤ p) &&
  decide ((p - cfg.dataAddr len) % 32 = 0) && decide ((p - cfg.dataAddr len) / 32 < cfg.ndata)

/-- A `u16` base pointer of seven consecutive data words. -/
def QCfg.dptr7 (cfg : QCfg) (len p : Nat) : Bool :=
  cfg.dptr len p && decide ((p - cfg.dataAddr len) / 32 + 7 ≤ cfg.ndata)

/-- A `u8` constant index. -/
def QCfg.c8 (cfg : QCfg) (c : Nat) : Bool := decide (cfg.chead + c < cfg.pre.length) &&
  decide (c < 256)

/-- A (constant, pointer) term. -/
def QCfg.t3 (cfg : QCfg) (len : Nat) (t : Nat × Nat) : Bool := cfg.c8 t.1 && cfg.dptr len t.2

/-- **The operands of `modarith7` are well-formed**: every constant index and pointer is in
    range, every block has its fixed size, every count fits a byte. `wfStep` asks in addition that
    only the groups whose acceptance and meaning are proved occur (`MA7.proved`). -/
def MA7.ok (cfg : QCfg) (len : Nat) (m : MA7) : Bool :=
  (match m.cond with | some p => cfg.dptr len p | none => true) &&
  (match m.seed with | some c => cfg.c8 c | none => true) &&
  decide (m.lin.length < 256) && decide (m.rows.length < 256) && decide (m.pairs.length < 256) &&
  decide (m.mems.length < 256) && decide (m.prods.length < 256) &&
  m.lin.all (fun b => decide (b.length = 7) && b.all (cfg.t3 len)) &&
  m.rows.all (fun r => cfg.dptr len r.1 && decide (r.2.length = 7) && r.2.all (cfg.t3 len)) &&
  m.pairs.all (fun q => cfg.dptr7 len q.1 && cfg.dptr7 len q.2.1 &&
    decide (q.2.2.length = 13) && q.2.2.all cfg.c8) &&
  m.mems.all (cfg.t3 len) &&
  m.prods.all (fun t => cfg.c8 t.1 && cfg.dptr len t.2.1 && cfg.dptr len t.2.2)

/-- **The groups that are proved**: all but `BILIN7_PAIRWISE`, which must be empty (its loop then
    runs zero times). The deployed program never uses it. -/
def MA7.proved (m : MA7) : Bool := m.pairs.isEmpty

/-- **One instruction is well-formed at `a`** (decided). Pushes: a live top is spilled below the
    stack's end; the operands are in range. `add`, `mul`: a live top and a spilled word. The
    in-place arms: a live top. `fold_selector`: a live top with nothing spilled below it, the bucket
    in range, and the power in range unless it is 0: the arm does not read the table then (template
    `QuotientNumeratorBlock.yul:1178`), and a program that needs no power has no table. The native
    frames: the identity's index is a case of the inner switch. -/
def wfStep (cfg : QCfg) (len : Nat) (a : QAbs) : QInstr → Bool
  | .pushMem p => cfg.dptr len p && (!a.top || decide (a.depth < cfg.nstack))
  | .pushConstU8 c => cfg.c8 c && (!a.top || decide (a.depth < cfg.nstack))
  | .add | .mul => a.top && decide (1 ≤ a.depth)
  | .neg => a.top
  | .addConstU8 c | .mulConstU8 c => a.top && cfg.c8 c
  | .addMemU16 p | .mulMemU16 p => a.top && cfg.dptr len p
  | .addConstMem p c => a.top && (cfg.dptr len p && cfg.c8 c)
  | .addProd p q => a.top && (cfg.dptr len p && cfg.dptr len q)
  | .runProdConst ts => a.top && (decide (ts.length < 65536) &&
      ts.all fun t => cfg.dptr len t.1 && cfg.dptr len t.2.1 && cfg.c8 t.2.2)
  | .lin7 ts => decide (ts.length = 7) && ts.all (cfg.t3 len) &&
      (!a.top || decide (a.depth < cfg.nstack))
  | .modarith7 m => m.ok cfg len && m.proved && (!a.top || decide (a.depth < cfg.nstack))
  | .foldSelector idx gap => a.top && decide (a.depth = 0) && decide (idx < cfg.nsel) &&
      decide (idx < 256) && decide (gap = 0 ∨ gap < cfg.npow) && decide (gap < 65536)
  | .native (.ident k) => decide (k < cfg.nident) && decide (k < 65536)
  | .native _ => true

/-- The fold of `wfStep` along `stepAbs`, and at the end the epilogue's condition (template
    line 1192): no live top. -/
def wfFrom (cfg : QCfg) (len : Nat) : QAbs → List QInstr → Bool
  | a, [] => !a.top
  | a, i :: is => wfStep cfg len a i && wfFrom cfg len (stepAbs a i) is

/-- **The configuration's facts** (decided): the layout ends below `2^32`, the `y` word is in the
    data region, the tail is whole words and at least one word (a full-word read of the program's
    last bytes stays inside the payload). -/
def QCfg.ok (cfg : QCfg) (len : Nat) : Bool :=
  decide (cfg.endAddr len < 2 ^ 32) && decide (cfg.yIdx < cfg.ndata) &&
  decide (32 ≤ cfg.tail.size) && decide (cfg.tail.size % 32 = 0)

/-- **Well-formedness of a program**: the configuration's facts, then the fold of `wfStep`. -/
def wf (cfg : QCfg) (prog : List QInstr) : Bool :=
  cfg.ok (encodeProg prog).length && wfFrom cfg (encodeProg prog).length QAbs.init prog

/-! ### The abstract run -/

/-- One more instruction. -/
theorem absAt_succ (prog : List QInstr) (j : Nat) (hj : j < prog.length) :
    absAt prog (j + 1) = stepAbs (absAt prog j) prog[j] := by
  simp only [absAt, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The offset advances by the instruction's size. -/
theorem stepAbs_off (a : QAbs) (i : QInstr) : (stepAbs a i).off = a.off + i.size := by
  cases i <;> rfl

/-- The encoding has the instruction's size. -/
theorem encode_length (i : QInstr) : i.encode.length = i.size := by
  cases i with
  | native n => cases n <;> rfl
  | _ => simp [QInstr.encode, QInstr.size, u16]

/-- Every instruction has at least one byte. -/
theorem size_pos (i : QInstr) : 1 ≤ i.size := by
  cases i <;> simp [QInstr.size]

/-- The abstract offset before instruction `j` is the length of the encoded prefix. -/
theorem absAt_off (prog : List QInstr) (j : Nat) :
    (absAt prog j).off = (encodeProg (prog.take j)).length := by
  -- Strategy: generalize the fold's start; each step adds the instruction's size on both sides.
  suffices h : ∀ (l : List QInstr) (a : QAbs),
      (l.foldl stepAbs a).off = a.off + (encodeProg l).length by
    simpa [absAt, QAbs.init] using h (prog.take j) QAbs.init
  intro l
  induction l with
  | nil => intro a; simp [encodeProg]
  | cons i l ih =>
      intro a
      simp only [List.foldl_cons, ih, stepAbs_off, encodeProg, List.flatMap_cons,
        List.length_append, encode_length]
      omega

/-- **`wfFrom` read pointwise**: it holds exactly when `wfStep` holds at every index of the
    abstract run and the end condition holds after the last instruction. -/
theorem wfFrom_iff (cfg : QCfg) (len : Nat) (prog : List QInstr) :
    wfFrom cfg len QAbs.init prog = true ↔
      (∀ j (hj : j < prog.length), wfStep cfg len (absAt prog j) prog[j] = true) ∧
      (!(absAt prog prog.length).top) = true := by
  -- Strategy: generalize the start state; induction on the program.
  suffices h : ∀ (l : List QInstr) (a : QAbs), wfFrom cfg len a l = true ↔
      (∀ j (hj : j < l.length), wfStep cfg len ((l.take j).foldl stepAbs a) l[j] = true) ∧
      (!(l.foldl stepAbs a).top) = true by
    simpa [absAt] using h prog QAbs.init
  intro l
  induction l with
  | nil => intro a; exact ⟨fun h => ⟨fun j hj => absurd hj (Nat.not_lt_zero _), h⟩, fun h => h.2⟩
  | cons i l ih =>
      intro a
      simp only [wfFrom, Bool.and_eq_true, ih, List.length_cons, List.foldl_cons]
      constructor
      · rintro ⟨h0, h1, h2⟩
        refine ⟨fun j hj => ?_, h2⟩
        cases j with
        | zero => simpa using h0
        | succ j => simpa using h1 j (by omega)
      · rintro ⟨h1, h2⟩
        refine ⟨by simpa using h1 0 (by omega), fun j hj => ?_, h2⟩
        have := h1 (j + 1) (by omega)
        simpa using this

/-! ### The abstract run's facts -/

/-- **The spill depth stays within the stack** along a well-formed program: a push with a live top
    is allowed only below the stack's end (`wfStep`), pops only lower the depth, the native arm
    resets it. -/
theorem depth_le {cfg : QCfg} {prog : List QInstr} {len : Nat}
    (hw : ∀ j (hj : j < prog.length), wfStep cfg len (absAt prog j) prog[j] = true) :
    ∀ j, j ≤ prog.length → (absAt prog j).depth ≤ cfg.nstack := by
  intro j
  induction j with
  | zero => intro _; simp [absAt, QAbs.init]
  | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have hw := hw j (by omega)
      rw [absAt_succ prog j (by omega)]
      generalize prog[j] = i at hw
      cases i <;> cases ht : (absAt prog j).top <;>
        simp_all [stepAbs, wfStep, QAbs.pushD] <;> omega

/-- **Instruction `j` ends inside the program**: the encoded prefix up to `j + 1` is a prefix of
    the encoding. -/
theorem off_le {prog : List QInstr} (j : Nat) (hj : j < prog.length) :
    (absAt prog j).off + prog[j].size ≤ (encodeProg prog).length := by
  rw [← stepAbs_off, ← absAt_succ prog j hj, absAt_off]
  have e : encodeProg prog = encodeProg (prog.take (j + 1)) ++ encodeProg (prog.drop (j + 1)) := by
    conv => lhs; rw [← List.take_append_drop (j + 1) prog]
    simp only [encodeProg, List.flatMap_append]
  rw [e, List.length_append]; omega

/-- At the end of the program the offset is the program's length. -/
theorem off_end {prog : List QInstr} : (absAt prog prog.length).off = (encodeProg prog).length
    := by
  rw [absAt_off, List.take_length]

end Midfall.Ir.Qvm
