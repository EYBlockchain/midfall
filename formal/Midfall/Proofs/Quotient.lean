import Midfall.Ir.Blocks.Quotient.Block
import Midfall.Proofs.Yul.Bytes

/-!
# Midfall.Proofs.Quotient: facts of the interpreter that both halves of its proof use

## Purpose
The proof about the quotient interpreter has two halves that do not import each other: the check
accepts the block (`Proofs/Coverage/Blocks/Quotient`), and what the block means
(`Proofs/Algebra/Meaning/Quotient`). Both compute with the registers as small numbers, with the
switches' choice, and with the place where `modarith7` ends. Those facts are here, once.

## Main definitions
None.

## Main statements
* `bv_add`, `bv_sub`, `bv_shl`, `bv_eq`, `bv_shr16`, `bv_and16`, `ev_add`: arithmetic on words that
  hold small numbers.
* `pay_fields`: the two fields of `fold_selector`'s operand.
* `flags_bits`: the two bits of `modarith7`'s flags.
* `selSw_id`: the inner switch of `native_identity` chooses the case of the index.
* `romBytes_length`: the payload is exactly the read-only region's words.
* `MA7.ok_parts`: what the well-formedness of a `modarith7` gives.
* `row_split`, `mem_split`, `kEnd_eq`: where the groups of a `modarith7` stand in its bytes.

## Proof strategy
Word facts are reduced to natural numbers below `2^256`, then `omega`. Byte positions are lengths
of lists of fixed-width records (`length_flatMap_const`).

## Assumptions
The size bounds each lemma states.

## References
SPEC §18.10; `Midfall/Ir/Qvm/Instr.lean` (the encoding), `Midfall/Ir/Blocks/Quotient/Modarith7.lean`
(`MA7.kLin` and the others).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul

/-! ### Small numbers in words -/

/-- Addition of small numbers. -/
theorem bv_add (a b : Nat) : BitVec.ofNat 256 a + BitVec.ofNat 256 b = BitVec.ofNat 256 (a + b) :=
  BitVec.ofNat_add_ofNat a b

/-- Subtraction without wrap. -/
theorem bv_sub {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 256 a - BitVec.ofNat 256 b = BitVec.ofNat 256 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_small ha, toNat_ofNat_small (by omega),
    toNat_ofNat_small (by omega)]
  omega

/-- A left shift is a multiplication. -/
theorem bv_shl (c k : Nat) : BitVec.ofNat 256 c <<< k = BitVec.ofNat 256 (c * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_mul_mod]

/-- Equality of small numbers. -/
theorem bv_eq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 256 a = BitVec.ofNat 256 b) ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    rwa [toNat_ofNat_small ha, toNat_ofNat_small hb] at this
  · intro h; rw [h]

/-- `shr(16, v)` of a small number. -/
theorem bv_shr16 {v : Nat} (hv : v < 2 ^ 32) :
    Op2.eval .shr (BitVec.ofNat 256 16) (BitVec.ofNat 256 v) = BitVec.ofNat 256 (v / 65536) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Op2.eval, BitVec.toNat_ushiftRight, toNat_ofNat_small hv,
    toNat_ofNat_small (show 16 < 2 ^ 32 by decide), Nat.shiftRight_eq_div_pow]
  rw [toNat_ofNat_small (by omega)]

/-- `and(v, 0xffff)` of a small number. -/
theorem bv_and16 {v : Nat} (hv : v < 2 ^ 32) :
    Op2.eval .and (BitVec.ofNat 256 v) (BitVec.ofNat 256 0xffff) =
      BitVec.ofNat 256 (v % 65536) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Op2.eval, BitVec.toNat_and, toNat_ofNat_small hv,
    toNat_ofNat_small (show 0xffff < 2 ^ 32 by decide)]
  rw [toNat_ofNat_small (by omega), show (0xffff : Nat) = 2 ^ 16 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

/-- `add` on words, folded. -/
theorem ev_add (x y : U256) : Op2.add.eval x y = x + y := rfl

/-- **The two fields of the operand word** (template 1155–1156): the bucket and the power. -/
theorem pay_fields (x g : Nat) (hx : x < 256) (hg : g < 65536) :
    BitVec.ofNat 256 (x * 65536 + g) >>> 16 = BitVec.ofNat 256 x ∧
      BitVec.ofNat 256 (x * 65536 + g) &&& 65535#256 = BitVec.ofNat 256 g := by
  have h1 := bv_shr16 (v := x * 65536 + g) (by omega)
  have h2 := bv_and16 (v := x * 65536 + g) (by omega)
  rw [show (x * 65536 + g) / 65536 = x by omega] at h1
  rw [show (x * 65536 + g) % 65536 = g by omega] at h2
  exact ⟨by simpa [Op2.eval] using h1, by simpa [Op2.eval] using h2⟩

/-- `and(flags, 1)` and `and(flags, 2)`: the condition and seed bits. -/
theorem flags_bits (m : MA7) :
    Op2.and.eval (BitVec.ofNat 256 m.flags) (BitVec.ofNat 256 1) =
      BitVec.ofNat 256 (if m.cond.isSome then 1 else 0) ∧
    Op2.and.eval (BitVec.ofNat 256 m.flags) (BitVec.ofNat 256 2) =
      BitVec.ofNat 256 (if m.seed.isSome then 2 else 0) := by
  cases hc : m.cond <;> cases hs : m.seed <;>
    simp only [MA7.flags, hc, hs, Option.isSome, ite_true, ite_false, Bool.false_eq_true] <;>
    constructor <;> decide

/-- **The inner switch selects the index's case**: the keys are `0 … n - 1`. -/
theorem selSw_id {n k : Nat} (hk : k < n) (h : k < 65536) :
    selSw n (fun j => j) (BitVec.ofNat 256 k) = k := by
  have : (List.range n).find? (fun j => decide (BitVec.ofNat 256 j = BitVec.ofNat 256 k)) =
      some k := by
    rw [List.find?_range_eq_some]
    refine ⟨by simp, List.mem_range.mpr hk, fun j hj => ?_⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro e
    have := (bv_eq (by omega) (by omega)).mp e
    omega
  simp [selSw, this]

/-! ### The payload's length -/

/-- Every word's bytes are 32 bytes. -/
theorem wordBytes_length (w : U256) : (Bytes.wordBytes w).length = 32 := by
  simp [Bytes.wordBytes]

/-- The bytes of a list of words are 32 per word. -/
theorem words_length (cs : List U256) : (cs.flatMap Bytes.wordBytes).length = 32 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.flatMap_cons, List.length_append, wordBytes_length, ih,
      List.length_cons]; omega

/-- **The payload fills the read-only region exactly**: constants, program, zero padding to a
    word, the tail (whole words). -/
theorem romBytes_length {cfg : QCfg} {prog : List QInstr} (htl : cfg.tail.size % 32 = 0) :
    (cfg.romBytes prog).length = 32 * cfg.nrom (encodeProg prog).length := by
  have := Nat.div_mul_le_self ((encodeProg prog).length + 31) 32
  have := Nat.lt_div_mul_add (a := (encodeProg prog).length + 31) (b := 32) (by decide)
  simp only [QCfg.romBytes, QCfg.nrom, List.length_append, words_length, List.length_replicate,
    Array.length_toList]
  omega

/-! ### Where the parts of `modarith7` are -/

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

/-- The header's length: flags, the optional condition and seed, five counts. -/
theorem MA7.head_length (m : MA7) :
    m.head.length = 6 + (if m.cond.isSome then 2 else 0) + (if m.seed.isSome then 1 else 0) := by
  cases hc : m.cond <;> cases hs : m.seed <;> simp [MA7.head, hc, hs, u16] <;> omega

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

section
variable {cfg : QCfg} {m : MA7}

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

end

end Midfall.Proofs.Quotient
