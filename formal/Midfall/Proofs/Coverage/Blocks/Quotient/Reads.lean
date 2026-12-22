import Midfall.Proofs.Coverage.Blocks.Quotient.Arith

/-!
# Midfall.Proofs.Coverage.Blocks.Quotient.Reads: the reads of the program and of the constants

## Purpose
Every arm of the interpreter reads its operands from the payload at the program counter: a byte,
two or three leading bytes, or a full word whose fields are extracted. This file says which of
these reads the check accepts at the bound, with which annotation, and what the fields of a word
are; and it collects in one structure (`At`) what the acceptance of an arm uses about the
instruction at hand. Layer: coverage (SPEC §3).

## Main definitions
* `pbyte`: the payload's byte at a program byte.
* `At`: a well-formed instruction placed in the program at abstract state `a`.

## Main statements
* `word_ok`: a full-word read at any program byte is accepted (the tail covers its overrun);
  `byte_ok`, `top2_ok`, `top3_ok`: the one- to three-byte reads; `const_ok`: a constant's read.
* `fld8`, `fld16`: a `u8` and a `u16` field of a full-word read.
* `byteFrom_flatMap`: a byte inside a list of fixed-size chunks; `linBytes_byte`: of a list of
  (constant, pointer) terms.
* `encode_byte0`: an instruction's first byte is its opcode.

## Proof strategy
The word fields of `Arith.lean` (`wbyte`, `wpair`) turn a full-word read into its bytes; the bytes
of an instruction are those of its encoding (`At.bytes`, from `prog_byte`).

## Assumptions
`Fit`; the tail has at least one word (`Qvm.wf`).

## References
SPEC §7.1, §18.10; `Midfall/Ir/Qvm/Instr.lean` (the encoding).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul Midfall.Proofs.Quotient

/-- The encoding's first byte is the opcode. -/
theorem encode_byte0 (i : QInstr) : byteFrom i.encode 0 = UInt8.ofNat i.op := by
  cases i with
  | native n => cases n <;> rfl
  | _ => rfl

/-- **A byte inside a list of chunks of size `n`**: byte `t` of chunk `b`. -/
theorem byteFrom_flatMap {α : Type} (L : List α) (f : α → List UInt8) (n : Nat)
    (hf : ∀ x ∈ L, (f x).length = n) (b t : Nat) (hb : b < L.length) (ht : t < n)
    (R : List UInt8) : byteFrom (L.flatMap f ++ R) (n * b + t) = byteFrom (f L[b]) t := by
  induction L generalizing b with
  | nil => simp at hb
  | cons x L ih =>
    have hx := hf x List.mem_cons_self
    rw [List.flatMap_cons, List.append_assoc]
    cases b with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      exact byteFrom_append_left (by omega)
    | succ b =>
      rw [show n * (b + 1) + t = (f x).length + (n * b + t) by rw [Nat.mul_succ]; omega,
        byteFrom_append_right, List.getElem_cons_succ]
      exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) b (by simpa using hb)

/-- An in-range element of a list, read with a default, is in the list. -/
theorem getD_mem {α : Type} {L : List α} {b : Nat} (hb : b < L.length) (d : α) :
    L.getD b d = L[b] ∧ L.getD b d ∈ L := by
  have e : L.getD b d = L[b] := by simp [List.getD_eq_getElem?_getD, hb]
  exact ⟨e, e ▸ List.getElem_mem hb⟩

/-- Byte `s` of term `i` of a seven-term block. -/
theorem linBytes_byte (l : List (Nat × Nat)) (i s : Nat) (hi : i < l.length) (hs : s < 3) :
    byteFrom (linBytes l) (3 * i + s) =
      byteFrom (term3 (l.getD i (0, 0)).1 (l.getD i (0, 0)).2) s := by
  rw [linBytes, ← List.append_nil (List.flatMap _ _),
    byteFrom_flatMap l _ 3 (fun _ _ => rfl) i s hi hs, (getD_mem hi _).1]

/-- **The payload's byte at program byte `k`.** -/
abbrev pbyte (cfg : QCfg) (prog : List QInstr) (k : Nat) : UInt8 :=
  byteFrom (cfg.romBytes prog) (32 * cfg.pre.length + k)

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr}

/-- **A full-word read at program byte `k` is accepted** at the bound: the word may run past the
    program's end, but the tail (at least one word) keeps it inside the read-only region. The
    annotation is the payload's word there. -/
theorem word_ok (h : Fit L cfg prog) (ht : 32 ≤ cfg.tail.size) (S0 : SState) (d k : Nat)
    (hk : k < qlen prog) :
    romOk L (Dh L cfg prog S0 d) (BitVec.ofNat 256 (cfg.progAddr + k)) .word
      (wAt cfg (qRom cfg prog) k) = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  refine romOk_q h S0 d (by decide) (by omega) (by simp only [RomOp.len]; omega) ?_
  rw [show cfg.progAddr + k - cfg.base = 32 * cfg.pre.length + k by omega]
  simp only [RomOp.apply, wAt_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A byte read at program byte `k` is accepted** at the bound when that byte is `v`. -/
theorem byte_ok (h : Fit L cfg prog) (S0 : SState) (d k v : Nat) (hk : k < qlen prog)
    (hv : v < 256)
    (hby : byteFrom (cfg.romBytes prog) (32 * cfg.pre.length + k) = UInt8.ofNat v) :
    romOk L (Dh L cfg prog S0 d) (BitVec.ofNat 256 (cfg.progAddr + k)) .byte0
      v = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  refine romOk_q h S0 d (by decide) (by omega) (by simp only [RomOp.len]; omega) ?_
  rw [rom_byte0, show cfg.progAddr + k - cfg.base = 32 * cfg.pre.length + k by omega, hby]
  simp [Nat.mod_eq_of_lt hv]

/-- **A `u16` read at program byte `k` is accepted** at the bound when its two bytes are `v`'s. -/
theorem top2_ok (h : Fit L cfg prog) (S0 : SState) (d k v : Nat) (hk : k + 2 ≤ qlen prog)
    (hv : v < 65536)
    (h0 : byteFrom (cfg.romBytes prog) (32 * cfg.pre.length + k) = UInt8.ofNat (v / 256))
    (h1 : byteFrom (cfg.romBytes prog) (32 * cfg.pre.length + (k + 1)) = UInt8.ofNat v) :
    romOk L (Dh L cfg prog S0 d) (BitVec.ofNat 256 (cfg.progAddr + k)) (.top 2)
      v = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  refine romOk_q h S0 d (by decide) (by omega) (by simp only [RomOp.len]; omega) ?_
  rw [rom_top _ _ 2 (by decide)]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  rw [show cfg.progAddr + k - cfg.base = 32 * cfg.pre.length + k by omega, Nat.add_assoc, h0,
    h1]
  simp only [UInt8.toNat_ofNat']
  apply congrArg (BitVec.ofNat 256); omega

/-- **A three-byte read at program byte `k` is accepted** at the bound when its bytes are those of
    the `u8` `x` and the `u16` `v`; its value is `65536 x + v`. -/
theorem top3_ok (h : Fit L cfg prog) (S0 : SState) (d k x v : Nat) (hk : k + 3 ≤ qlen prog)
    (hx : x < 256) (hv : v < 65536) (h0 : pbyte cfg prog k = UInt8.ofNat x)
    (h1 : pbyte cfg prog (k + 1) = UInt8.ofNat (v / 256))
    (h2 : pbyte cfg prog (k + 2) = UInt8.ofNat v) :
    romOk L (Dh L cfg prog S0 d) (BitVec.ofNat 256 (cfg.progAddr + k)) (.top 3)
      (x * 65536 + v) = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  refine romOk_q h S0 d (by decide) (by omega) (by simp only [RomOp.len]; omega) ?_
  rw [rom_top _ _ 3 (by decide)]
  simp only [pbyte] at h0 h1 h2
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  rw [show cfg.progAddr + k - cfg.base = 32 * cfg.pre.length + k by omega, Nat.add_assoc,
    Nat.add_assoc, h0, h1, h2]
  simp only [UInt8.toNat_ofNat']
  apply congrArg (BitVec.ofNat 256); omega

/-- **A `u8` field of a full-word read**: `byte(t, w)` of the word at program byte `k`. -/
theorem fld8 {k t c : Nat} (ht : t < 32) (hc : c < 256)
    (h : pbyte cfg prog (k + t) = UInt8.ofNat c) :
    Op2.byte.eval (BitVec.ofNat 256 t) (BitVec.ofNat 256 (wAt cfg (qRom cfg prog) k)) =
      BitVec.ofNat 256 c := by
  rw [wAt_eq]
  refine (wbyte _ _ t ht).trans ?_
  simp only [pbyte] at h
  rw [Nat.add_assoc, h]
  simp [Nat.mod_eq_of_lt hc]

/-- **A `u16` field of a full-word read**: `and(shr(8 (30 - j), w), 0xffff)` of the word at program
    byte `k` is the field at its bytes `j`, `j + 1`. -/
theorem fld16 {k v : Nat} (j : Nat) (hj : j + 2 ≤ 32) (hv : v < 65536)
    (h0 : pbyte cfg prog (k + j) = UInt8.ofNat (v / 256))
    (h1 : pbyte cfg prog (k + (j + 1)) = UInt8.ofNat v) :
    Op2.and.eval (Op2.shr.eval (BitVec.ofNat 256 (8 * (32 - (j + 2))))
      (BitVec.ofNat 256 (wAt cfg (qRom cfg prog) k))) (BitVec.ofNat 256 0xffff) =
      BitVec.ofNat 256 v := by
  rw [wAt_eq]
  refine (wpair _ _ j hj).trans ?_
  simp only [pbyte] at h0 h1
  rw [Nat.add_assoc, Nat.add_assoc, h0, h1]
  simp only [UInt8.toNat_ofNat']
  congr 1; omega

/-- **A constant read is accepted** at the bound: the word at constant `c` is the constant. -/
theorem const_ok (h : Fit L cfg prog) (S0 : SState) (d c : Nat)
    (hc : cfg.chead + c < cfg.pre.length) :
    romOk L (Dh L cfg prog S0 d) (BitVec.ofNat 256 (cfg.constAddr + c * 32)) .word
      (cAt cfg c) = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  refine romOk_q h S0 d (by decide) (by simp only [QCfg.constAddr]; omega)
    (by simp only [RomOp.len, QCfg.constAddr]; omega) ?_
  rw [show cfg.constAddr + c * 32 - cfg.base = 32 * (cfg.chead + c) by
    simp only [QCfg.constAddr]; omega]
  simp only [RomOp.apply, pre_word cfg prog _ hc, cAt, QCfg.const, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hc, Option.getD_some, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

/-! ### An instruction in the program -/

/-- **A well-formed instruction `i` at abstract state `a` of the program**: what the acceptance of
    its arm uses, when the arms printed are those of the opcodes `ops`. All of it follows from
    `Qvm.wf` at the instruction's index. -/
structure At (L : Layout) (cfg : QCfg) (prog : List QInstr) (ops : List Nat) (a : QAbs)
    (i : QInstr) : Prop where
  /-- The layout is below `2^32`. -/
  fit : Fit L cfg prog
  /-- The payload goes on for a word after the program. -/
  tail : 32 ≤ cfg.tail.size
  /-- The opcodes are one byte each. -/
  opsLt : ∀ x ∈ ops, x < 256
  /-- The instruction's arm is printed. -/
  op : i.op ∈ ops
  /-- The spilled words are inside the stack. -/
  depth : a.depth ≤ cfg.nstack
  /-- The instruction is well formed at `a`. -/
  wf : wfStep cfg (qlen prog) a i = true
  /-- The instruction is inside the program. -/
  off : a.off + i.size ≤ qlen prog
  /-- The payload holds its bytes. -/
  bytes : ∀ t, t < i.size → pbyte cfg prog (a.off + t) = byteFrom i.encode t

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {ops : List Nat} {a : QAbs} {i : QInstr}

/-- **The `u16` operand right after the opcode**, of value `v`: its read is accepted. -/
theorem At.u16_ok (A : At L cfg prog ops a i) {S0 : SState} {v : Nat} (h3 : 3 ≤ i.size)
    (hv : v < 65536)
    (he : byteFrom i.encode 1 = UInt8.ofNat (v / 256) ∧ byteFrom i.encode 2 = UInt8.ofNat v) :
    romOk L (Dh L cfg prog S0 a.depth)
      (BitVec.ofNat 256 (cfg.progAddr + (a.off + 1))) (.top 2) v = true := by
  have ho := A.off
  exact top2_ok A.fit S0 a.depth _ v (by omega) hv ((A.bytes 1 (by omega)).trans he.1)
    ((A.bytes 2 (by omega)).trans he.2)

/-- **A data pointer**: it fits two bytes, it is the address of a data word, and that word is
    meaningful at every bound. -/
theorem dptr_facts (h : Fit L cfg prog) {S0 : SState} (hP : QPre L cfg S0) {p : Nat}
    (hp : cfg.dptr (qlen prog) p = true) : p < 65536 ∧
      cfg.dataAddr (qlen prog) + 32 * ((p - cfg.dataAddr (qlen prog)) / 32) = p ∧
      (p - cfg.dataAddr (qlen prog)) / 32 < cfg.ndata ∧
      ∀ d, (Dh L cfg prog S0 d).has L "data"
        ((p - cfg.dataAddr (qlen prog)) / 32) = true := by
  simp only [QCfg.dptr, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
  exact ⟨h1, by omega, h4, fun d => hasQ_data h hP d _ h4⟩

end

end Midfall.Proofs.Coverage.Qvm
