import Midfall.Proofs.Coverage.Qvm.CLoop

/-!
# Midfall.Proofs.Coverage.Qvm.Ma7Bytes: the payload's bytes, as the wide arms read them

## Purpose
The facts about the payload that the arms with multi-byte operands need (`modarith7`, template
889–1052; `fold_selector`; `native_identity`): which reads of the program the check accepts, the
fields of a full-word read, and which bytes of the payload are which field of which record of
which `modarith7` group.

## Main definitions
* `pbyte`: the payload's byte at a program byte.
* `Ma7At`: a well-formed `modarith7` placed in the program at abstract state `a`.
* `Rec3`: the three bytes of a (constant, pointer) term are at a program byte.

## Main statements
* `word_ok`: a full-word read at any program byte is accepted (the tail covers its overrun);
  `byte_ok`, `top2_ok`, `top3_ok`: the one- to three-byte reads.
* `fld8`, `fld16`: a `u8` and a `u16` field of a full-word read.
* `byteFrom_flatMap`: a byte inside a list of fixed-size chunks.
* `ma7_counts`: the header's five counts.
* `Ma7At.byte`: byte `t` of record `b` of a group; `lin_rec`, `row_head`, `row_rec`, `mem_rec`,
  `prod_byte`: its instances, one per group.
* `kEnd_eq`: the last group ends at the instruction's last byte.

## Proof strategy
Byte positions are split with `byteFrom_append_left/right`; the word fields of `Arith.lean`
(`wbyte`, `wpair`) turn a full-word read into its bytes. A group is one factor
`L.flatMap f` of the encoding, so one lemma about `X ++ (L.flatMap f ++ R)` serves the four groups.

## Assumptions
The tail has at least one word (`Qvm.wf`), the groups' records have their fixed sizes (`MA7.ok`).

## References
`Instr.lean` (`MA7.encode`), `Builder.lean` (`MA7.kLin` and the other offsets).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul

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

/-- The total length of chunks of size `n`. -/
theorem length_flatMap_const {α : Type} (L : List α) (f : α → List UInt8) (n : Nat)
    (hf : ∀ x ∈ L, (f x).length = n) : (L.flatMap f).length = n * L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons, List.length_append, hf x List.mem_cons_self,
      ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)), List.length_cons, Nat.mul_succ]
    omega

/-- A `LIN7` block of seven terms is 21 bytes. -/
theorem linBytes_length (b : List (Nat × Nat)) (h : b.length = 7) : (linBytes b).length = 21 := by
  rw [linBytes, length_flatMap_const b _ 3 (fun _ _ => rfl), h]

/-- **The payload's byte at program byte `k`.** -/
abbrev pbyte (cfg : QCfg) (prog : List QInstr) (k : Nat) : UInt8 :=
  byteFrom (cfg.romBytes prog) (32 * cfg.pre.length + k)

section
variable {cfg : QCfg} {prog : List QInstr}

/-- **A full-word read at program byte `k` is accepted** at the bound: the word may run past the
    program's end, but the tail (at least one word) keeps it inside the read-only region. The
    annotation is the payload's word there. -/
theorem word_ok (h : Fit cfg prog) (ht : 32 ≤ cfg.tail.length) (S0 : SState) (d k : Nat)
    (hk : k < qlen prog) :
    romOk (qLayout cfg prog) (Dh cfg prog S0 d) (BitVec.ofNat 256 (cfg.progAddr + k)) .word
      (wAt cfg (cfg.romBytes prog) k) = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  refine romOk_q h S0 d (by decide) (by omega) (by simp only [RomOp.len]; omega) ?_
  rw [show cfg.progAddr + k - cfg.base = 32 * cfg.pre.length + k by omega]
  simp only [RomOp.apply, wAt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A byte read at program byte `k` is accepted** at the bound when that byte is `v`. -/
theorem byte_ok (h : Fit cfg prog) (S0 : SState) (d k v : Nat) (hk : k < qlen prog)
    (hv : v < 256)
    (hby : byteFrom (cfg.romBytes prog) (32 * cfg.pre.length + k) = UInt8.ofNat v) :
    romOk (qLayout cfg prog) (Dh cfg prog S0 d) (BitVec.ofNat 256 (cfg.progAddr + k)) .byte0
      v = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  refine romOk_q h S0 d (by decide) (by omega) (by simp only [RomOp.len]; omega) ?_
  rw [rom_byte0, show cfg.progAddr + k - cfg.base = 32 * cfg.pre.length + k by omega, hby]
  simp [Nat.mod_eq_of_lt hv]

/-- **A `u16` read at program byte `k` is accepted** at the bound when its two bytes are `v`'s. -/
theorem top2_ok (h : Fit cfg prog) (S0 : SState) (d k v : Nat) (hk : k + 2 ≤ qlen prog)
    (hv : v < 65536)
    (h0 : byteFrom (cfg.romBytes prog) (32 * cfg.pre.length + k) = UInt8.ofNat (v / 256))
    (h1 : byteFrom (cfg.romBytes prog) (32 * cfg.pre.length + (k + 1)) = UInt8.ofNat v) :
    romOk (qLayout cfg prog) (Dh cfg prog S0 d) (BitVec.ofNat 256 (cfg.progAddr + k)) (.top 2)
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
theorem top3_ok (h : Fit cfg prog) (S0 : SState) (d k x v : Nat) (hk : k + 3 ≤ qlen prog)
    (hx : x < 256) (hv : v < 65536) (h0 : pbyte cfg prog k = UInt8.ofNat x)
    (h1 : pbyte cfg prog (k + 1) = UInt8.ofNat (v / 256))
    (h2 : pbyte cfg prog (k + 2) = UInt8.ofNat v) :
    romOk (qLayout cfg prog) (Dh cfg prog S0 d) (BitVec.ofNat 256 (cfg.progAddr + k)) (.top 3)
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
    Op2.byte.eval (BitVec.ofNat 256 t) (BitVec.ofNat 256 (wAt cfg (cfg.romBytes prog) k)) =
      BitVec.ofNat 256 c := by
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
      (BitVec.ofNat 256 (wAt cfg (cfg.romBytes prog) k))) (BitVec.ofNat 256 0xffff) =
      BitVec.ofNat 256 v := by
  refine (wpair _ _ j hj).trans ?_
  simp only [pbyte] at h0 h1
  rw [Nat.add_assoc, Nat.add_assoc, h0, h1]
  simp only [UInt8.toNat_ofNat']
  congr 1; omega

end

/-- The header's length: flags, the optional condition and seed, five counts. -/
theorem MA7.head_length (m : MA7) :
    m.head.length = 6 + (if m.cond.isSome then 2 else 0) + (if m.seed.isSome then 1 else 0) := by
  cases hc : m.cond <;> cases hs : m.seed <;> simp [MA7.head, hc, hs, u16] <;> omega

/-- A byte of the encoding after the opcode is a byte of the operands. -/
theorem ma7_byte_succ (m : MA7) (t : Nat) :
    byteFrom (QInstr.modarith7 m).encode (t + 1) = byteFrom m.encode t := by
  simp [QInstr.encode, byteFrom]

/-- **The header's first bytes**: the flags, the condition pointer's two bytes, the seed. -/
theorem ma7_head_bytes (m : MA7) :
    byteFrom (QInstr.modarith7 m).encode 1 = UInt8.ofNat m.flags ∧
    (∀ p, m.cond = some p → byteFrom (QInstr.modarith7 m).encode 2 = UInt8.ofNat (p / 256) ∧
      byteFrom (QInstr.modarith7 m).encode 3 = UInt8.ofNat p) ∧
    (∀ c, m.seed = some c → byteFrom (QInstr.modarith7 m).encode
      (2 + (if m.cond.isSome then 2 else 0)) = UInt8.ofNat c) := by
  refine ⟨by simp [QInstr.encode, MA7.encode, MA7.head, byteFrom], fun p hp => ?_, fun c hc => ?_⟩
  · simp [QInstr.encode, MA7.encode, MA7.head, byteFrom, hp, u16]
  · cases hp : m.cond <;> simp [QInstr.encode, MA7.encode, MA7.head, byteFrom, hp, hc, u16]

/-- **The five count bytes** of the header, at encoding bytes `kCounts - o + t`. -/
theorem ma7_counts (m : MA7) (t : Nat) (ht : t < 5) :
    byteFrom (QInstr.modarith7 m).encode
      (2 + (if m.cond.isSome then 2 else 0) + (if m.seed.isSome then 1 else 0) + t) =
      UInt8.ofNat ([m.lin.length, m.rows.length, m.pairs.length, m.mems.length,
        m.prods.length].getD t 0) := by
  rw [show 2 + (if m.cond.isSome then 2 else 0) + (if m.seed.isSome then 1 else 0) + t =
    (1 + (if m.cond.isSome then 2 else 0) + (if m.seed.isSome then 1 else 0) + t) + 1 by omega,
    ma7_byte_succ, MA7.encode, List.append_assoc, List.append_assoc, List.append_assoc,
    List.append_assoc, byteFrom_append_left (by rw [MA7.head_length]; omega)]
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  cases hc : m.cond <;> cases hs : m.seed <;>
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [MA7.head, hc, hs, u16, byteFrom]

/-! ### A `modarith7` in the program -/

/-- **A well-formed `modarith7` at abstract state `a` of the program**: what the acceptance of its
    parts uses (all of it follows from `Qvm.wf`). -/
structure Ma7At (cfg : QCfg) (prog : List QInstr) (a : QAbs) (m : MA7) : Prop where
  /-- The layout is below `2^32`. -/
  fit : Fit cfg prog
  /-- The payload goes on for a word after the program. -/
  tail : 32 ≤ cfg.tail.length
  /-- The operands are in range. -/
  ok : m.ok cfg (qlen prog) = true
  /-- The pairwise group is empty. -/
  pairs : m.pairs = []
  /-- A live top is spilled inside the stack. -/
  spill : a.top = false ∨ a.depth < cfg.nstack
  /-- The instruction is inside the program. -/
  off : a.off + (QInstr.modarith7 m).size ≤ qlen prog
  /-- The payload holds its bytes. -/
  bytes : ∀ t, t < (QInstr.modarith7 m).size →
    pbyte cfg prog (a.off + t) = byteFrom (QInstr.modarith7 m).encode t

/-- `Ma7At` from the facts the loop theorem has. -/
theorem Ma7At.mk' {cfg : QCfg} {prog : List QInstr} {a : QAbs} {m : MA7} (h : Fit cfg prog)
    (ht : 32 ≤ cfg.tail.length) (hw : wfStep cfg (qlen prog) a (.modarith7 m) = true)
    (hoff : a.off + (QInstr.modarith7 m).size ≤ qlen prog)
    (hb : ∀ t, t < (QInstr.modarith7 m).size →
      pbyte cfg prog (a.off + t) = byteFrom (QInstr.modarith7 m).encode t) :
    Ma7At cfg prog a m := by
  simp only [wfStep, MA7.proved, Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hw
  exact ⟨h, ht, hw.1.1, hw.1.2, hw.2, hoff, hb⟩

/-- **What `MA7.ok` gives**, in parts: the condition pointer, the seed, the counts below 256, and
    every record of every group but the pairwise one. -/
theorem MA7.ok_parts {cfg : QCfg} {len : Nat} {m : MA7} (h : m.ok cfg len = true) :
    (match m.cond with | some p => cfg.dptr len p | none => true) = true ∧
    (match m.seed with | some c => cfg.c8 c | none => true) = true ∧
    (m.lin.length < 256 ∧ m.rows.length < 256 ∧ m.pairs.length < 256 ∧ m.mems.length < 256 ∧
      m.prods.length < 256) ∧
    (∀ x ∈ m.lin, x.length = 7 ∧ ∀ t ∈ x, cfg.t3 len t = true) ∧
    (∀ x ∈ m.rows, cfg.dptr len x.1 = true ∧ x.2.length = 7 ∧ ∀ t ∈ x.2, cfg.t3 len t = true) ∧
    (∀ t ∈ m.mems, cfg.t3 len t = true) ∧
    (∀ t ∈ m.prods, cfg.c8 t.1 = true ∧ cfg.dptr len t.2.1 = true ∧ cfg.dptr len t.2.2 = true)
    := by
  simp only [MA7.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, l⟩, r⟩, -⟩, e⟩, q⟩ := h
  exact ⟨c1, c2, ⟨c3, c4, c5, c6, c7⟩, l, fun x hx => ⟨(r x hx).1.1, (r x hx).1.2, (r x hx).2⟩, e,
    fun x hx => ⟨(q x hx).1.1, (q x hx).1.2, (q x hx).2⟩⟩

/-- **A (constant, pointer) term is at program byte `k`**: its three bytes, inside the program,
    and its operands in range. -/
structure Rec3 (cfg : QCfg) (prog : List QInstr) (k : Nat) (t : Nat × Nat) : Prop where
  /-- Inside the program. -/
  lt : k < qlen prog
  /-- The operands are in range. -/
  ok : cfg.t3 (qlen prog) t = true
  /-- The bytes. -/
  bytes : ∀ s, s < 3 → pbyte cfg prog (k + s) = byteFrom (term3 t.1 t.2) s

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

section
variable {cfg : QCfg} {prog : List QInstr} {a : QAbs} {m : MA7}

/-- The operands up to the rows are `kRow - o - 1` bytes. -/
theorem row_split {len : Nat} (h : m.ok cfg len = true) (o : Nat) : ∃ X R,
    m.encode = X ++ (m.rows.flatMap (fun r => u16 r.1 ++ linBytes r.2) ++ R) ∧
    m.kRow o = o + 1 + X.length ∧
    ∀ x ∈ m.rows, (u16 x.1 ++ linBytes x.2).length = 23 := by
  obtain ⟨-, -, -, hl, hr, -⟩ := MA7.ok_parts h
  refine ⟨m.head ++ m.lin.flatMap linBytes, _, by simp only [MA7.encode, List.append_assoc]; rfl,
    ?_, fun x hx => by simp [u16, linBytes_length _ (hr x hx).2.1]⟩
  simp only [MA7.kRow, MA7.kLin, MA7.kCounts, List.length_append, MA7.head_length,
    length_flatMap_const m.lin linBytes 21 (fun x hx => linBytes_length x (hl x hx).1)]
  omega

/-- The operands up to the extra terms are `kMem - o - 1` bytes. -/
theorem mem_split {len : Nat} (h : m.ok cfg len = true) (hp : m.pairs = []) (o : Nat) :
    ∃ X, m.encode = X ++ (m.mems.flatMap
    (fun t => term3 t.1 t.2) ++ m.prods.flatMap
      (fun t => UInt8.ofNat t.1 :: (u16 t.2.1 ++ u16 t.2.2))) ∧
    m.kMem o = o + 1 + X.length := by
  obtain ⟨-, -, -, hl, -⟩ := MA7.ok_parts h
  obtain ⟨X, R, e, hk, hf⟩ := row_split h o
  refine ⟨m.head ++ m.lin.flatMap linBytes ++ m.rows.flatMap (fun r => u16 r.1 ++ linBytes r.2),
    by simp only [MA7.encode, hp, List.flatMap_nil, List.append_nil, List.append_assoc], ?_⟩
  simp only [MA7.kMem, MA7.kPair, MA7.kRow, MA7.kLin, MA7.kCounts, List.length_append,
    MA7.head_length, hp, List.length_nil, length_flatMap_const m.rows _ 23 hf,
    length_flatMap_const m.lin linBytes 21 (fun x hx => linBytes_length x (hl x hx).1)]
  omega

/-- **The last group ends at the instruction's last byte.** -/
theorem kEnd_eq {len : Nat} (h : m.ok cfg len = true) (hp : m.pairs = []) {o : Nat} :
    m.kProd o + 5 * m.prods.length = o + (QInstr.modarith7 m).size := by
  obtain ⟨X, e, hk⟩ := mem_split h hp o
  simp only [MA7.kProd, hk, QInstr.size, e, List.length_append,
    length_flatMap_const m.mems (fun t => term3 t.1 t.2) 3 (fun _ _ => rfl),
    length_flatMap_const m.prods (fun t => UInt8.ofNat t.1 :: (u16 t.2.1 ++ u16 t.2.2)) 5
      (fun _ _ => rfl)]
  omega

/-- **Byte `t` of record `b` of a group**: when the operands are `X`, then the group's records
    `L.flatMap f` of `w` bytes each, then `R`. -/
theorem Ma7At.byte (A : Ma7At cfg prog a m) {α : Type} {L : List α} {f : α → List UInt8}
    {w : Nat} {X R : List UInt8} (e : m.encode = X ++ (L.flatMap f ++ R))
    (hf : ∀ x ∈ L, (f x).length = w) {b t : Nat} (hb : b < L.length) (ht : t < w) :
    a.off + 1 + X.length + w * b + t < qlen prog ∧
      pbyte cfg prog (a.off + 1 + X.length + w * b + t) = byteFrom (f L[b]) t := by
  have h1 : (QInstr.modarith7 m).size = 1 + X.length + w * L.length + R.length := by
    simp only [QInstr.size, e, List.length_append, length_flatMap_const L f w hf]; omega
  have h2 : w * (b + 1) ≤ w * L.length := Nat.mul_le_mul_left w hb
  rw [Nat.mul_succ] at h2
  have hoff := A.off
  refine ⟨by omega, ?_⟩
  rw [show a.off + 1 + X.length + w * b + t = a.off + (X.length + (w * b + t) + 1) by omega,
    A.bytes _ (by omega), ma7_byte_succ, e, byteFrom_append_right,
    byteFrom_flatMap L f w hf b t hb ht R]

/-- **Term `i` of `LIN7` block `b`** is at program byte `kLin + 21 b + 3 i`. -/
theorem Ma7At.lin_rec (A : Ma7At cfg prog a m) {b i : Nat} (hb : b < m.lin.length) (hi : i < 7) :
    Rec3 cfg prog (m.kLin a.off + 21 * b + 3 * i) ((m.lin.getD b []).getD i (0, 0)) := by
  obtain ⟨-, -, -, hl, -⟩ := MA7.ok_parts A.ok
  obtain ⟨e, he⟩ := getD_mem hb []
  have hlb := (hl _ he).1
  have hk : m.kLin a.off = a.off + 1 + m.head.length := by
    simp only [MA7.kLin, MA7.kCounts, MA7.head_length]; omega
  obtain ⟨R, e'⟩ : ∃ R, m.encode = m.head ++ (m.lin.flatMap linBytes ++ R) :=
    ⟨_, by simp only [MA7.encode, List.append_assoc]; rfl⟩
  have H := fun s (hs : s < 3) => A.byte e' (fun x hx => linBytes_length x (hl x hx).1)
    hb (show 3 * i + s < 21 by omega)
  refine ⟨by have := (H 0 (by decide)).1; omega, (hl _ he).2 _ (getD_mem (by omega) _).2,
    fun s hs => ?_⟩
  rw [hk, Nat.add_assoc _ (3 * i), (H s hs).2, ← e, linBytes_byte _ i s (by omega) hs]

/-- **The left pointer of row `b`** is at program byte `kRow + 23 b`. -/
theorem Ma7At.row_head (A : Ma7At cfg prog a m) {b : Nat} (hb : b < m.rows.length) :
    m.kRow a.off + 23 * b + 2 ≤ qlen prog ∧
    pbyte cfg prog (m.kRow a.off + 23 * b) = UInt8.ofNat ((m.rows.getD b (0, [])).1 / 256) ∧
    pbyte cfg prog (m.kRow a.off + 23 * b + 1) = UInt8.ofNat (m.rows.getD b (0, [])).1 := by
  obtain ⟨X, R, e, hk, hf⟩ := row_split A.ok a.off
  have h0 := A.byte e hf hb (show 0 < 23 by decide)
  have h1 := A.byte e hf hb (show 1 < 23 by decide)
  rw [(getD_mem hb _).1, hk]
  exact ⟨by omega, h0.2.trans (by simp [u16, byteFrom]), h1.2.trans (by simp [u16, byteFrom])⟩

/-- **Term `i` of row `b`** is at program byte `kRow + 23 b + 2 + 3 i`. -/
theorem Ma7At.row_rec (A : Ma7At cfg prog a m) {b i : Nat} (hb : b < m.rows.length)
    (hi : i < 7) : Rec3 cfg prog (m.kRow a.off + 23 * b + 2 + 3 * i)
      ((m.rows.getD b (0, [])).2.getD i (0, 0)) := by
  obtain ⟨-, -, -, -, hr, -⟩ := MA7.ok_parts A.ok
  obtain ⟨X, R, e, hk, hf⟩ := row_split A.ok a.off
  obtain ⟨e', he⟩ := getD_mem hb (0, [])
  have hlb := (hr _ he).2.1
  have H := fun s (hs : s < 3) => A.byte e hf hb (show 2 + (3 * i + s) < 23 by omega)
  refine ⟨by have := (H 0 (by decide)).1; omega, (hr _ he).2.2 _ (getD_mem (by omega) _).2,
    fun s hs => ?_⟩
  rw [hk, show a.off + 1 + X.length + 23 * b + 2 + 3 * i + s =
    a.off + 1 + X.length + 23 * b + (2 + (3 * i + s)) by omega, (H s hs).2, ← e',
    show 2 = (u16 (m.rows.getD b (0, [])).1).length from rfl, byteFrom_append_right,
    linBytes_byte _ i s (by omega) hs]

/-- **Extra linear term `b`** is at program byte `kMem + 3 b`. -/
theorem Ma7At.mem_rec (A : Ma7At cfg prog a m) {b : Nat} (hb : b < m.mems.length) :
    Rec3 cfg prog (m.kMem a.off + 3 * b) (m.mems.getD b (0, 0)) := by
  obtain ⟨-, -, -, -, -, he, -⟩ := MA7.ok_parts A.ok
  obtain ⟨X, e, hk⟩ := mem_split A.ok A.pairs a.off
  have H := fun s (hs : s < 3) => A.byte e (fun _ _ => rfl) hb hs
  refine ⟨by have := (H 0 (by decide)).1; omega, he _ (getD_mem hb _).2, fun s hs => ?_⟩
  rw [hk, (H s hs).2, (getD_mem hb _).1]

/-- **Byte `s` of extra product `b`** is at program byte `kProd + 5 b + s`. -/
theorem Ma7At.prod_byte (A : Ma7At cfg prog a m) {b s : Nat} (hb : b < m.prods.length)
    (hs : s < 5) : m.kProd a.off + 5 * b + s < qlen prog ∧
      pbyte cfg prog (m.kProd a.off + 5 * b + s) =
        byteFrom (UInt8.ofNat (m.prods.getD b (0, 0, 0)).1 :: (u16 (m.prods.getD b (0, 0, 0)).2.1 ++
          u16 (m.prods.getD b (0, 0, 0)).2.2)) s := by
  obtain ⟨X, e, hk⟩ := mem_split A.ok A.pairs a.off
  have H := A.byte (X := X ++ m.mems.flatMap (fun t => term3 t.1 t.2)) (R := [])
    (L := m.prods) (f := fun t => UInt8.ofNat t.1 :: (u16 t.2.1 ++ u16 t.2.2))
    (by rw [e]; simp only [List.append_nil, List.append_assoc])
    (fun _ _ => rfl) hb hs
  simp only [List.length_append, length_flatMap_const m.mems (fun t => term3 t.1 t.2) 3
    (fun _ _ => rfl)] at H
  rw [show m.kProd a.off = a.off + 1 + (X.length + 3 * m.mems.length) by
    simp only [MA7.kProd, hk]; omega, (getD_mem hb _).1]
  exact H

end

end Midfall.Proofs.Coverage.Qvm
