import Midfall.Proofs.Coverage.Blocks.Quotient.Setup
import Midfall.Proofs.Quotient

/-!
# Midfall.Proofs.Coverage.Blocks.Quotient.Arith: words, bytes and read-only reads of the interpreter

## Purpose
The values of the bytecode reads (`byte(0, …)`, `shr(240, …)`, `shr(232, …)` of the payload), and
the read-only check `romOk` at the bound. Everything here is about the configuration and the
payload, not about any one arm.

## Main definitions
None: the file only has lemmas.

## Main statements
* `rom_byte0`, `rom_top`: the value of a leading-bytes read of a byte list.
* `prog_byte`, `pre_word`: the payload's bytes at the program and at a word before it.
* `romOk_q`: a read-only read at the bound is accepted when its bytes are in the region.

## Proof strategy
Bit-vector facts are reduced to natural numbers below `2^256`, then `omega`; payload facts are
list facts about `romBytes`.

## Assumptions
The size bounds each lemma states (`Fit`: the layout ends below `2^32`).

## References
`Instr.lean` (`QCfg`), `Setup.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul Midfall.Proofs.Quotient

/-! ### Leading-bytes reads -/

/-- `byte(0, wordFrom l q)` is the byte at `q`. -/
theorem rom_byte0 (l : List UInt8) (q : Nat) :
    RomOp.byte0.apply (wordFrom l q) = BitVec.ofNat 256 (byteFrom l q).toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 := Bytes.wordFrom_shr l q 1 (by decide)
  simp only [List.range_one, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
    Nat.add_zero, show 8 * (32 - 1) = 248 by decide] at h1
  have hb := UInt8.toNat_lt (byteFrom l q)
  simp only [RomOp.apply, Op2.eval, BitVec.toNat_ofNat, Nat.zero_mod]
  rw [ite_eq_right (by decide), BitVec.toNat_and, show 248 - 8 * 0 = 248 by decide, h1]
  rw [show (0xff : U256).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- `shr(8 (32 - k), wordFrom l q)` is the big-endian value of the `k` bytes at `q`. -/
theorem rom_top (l : List UInt8) (q k : Nat) (hk : k ≤ 32) :
    (RomOp.top k).apply (wordFrom l q) = BitVec.ofNat 256
      ((List.range k).foldl (fun a i => a * 256 + (byteFrom l (q + i)).toNat) 0) := by
  apply BitVec.eq_of_toNat_eq
  have h1 := Bytes.wordFrom_shr l q k hk
  simp only [RomOp.apply, Op2.eval, BitVec.toNat_ushiftRight]
  rw [toNat_ofNat_small (by omega), ← BitVec.toNat_ushiftRight, h1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt]
  rw [← h1]; exact BitVec.isLt _

/-! ### Fields of a full-word read -/

/-- The value of the leading `k + 1` bytes: one more byte than the leading `k`. -/
theorem pre_succ (l : List UInt8) (q k : Nat) :
    (List.range (k + 1)).foldl (fun a i => a * 256 + (byteFrom l (q + i)).toNat) 0 =
      (List.range k).foldl (fun a i => a * 256 + (byteFrom l (q + i)).toNat) 0 * 256 +
        (byteFrom l (q + k)).toNat := by
  rw [List.range_succ, List.foldl_append]; rfl

/-- **`byte(t, w)` of a payload word is its byte `t`.** -/
theorem wbyte (l : List UInt8) (q t : Nat) (ht : t < 32) :
    Op2.byte.eval (BitVec.ofNat 256 t) (BitVec.ofNat 256 (wordFrom l q).toNat) =
      BitVec.ofNat 256 (byteFrom l (q + t)).toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 := Bytes.wordFrom_shr l q (t + 1) (by omega)
  rw [pre_succ] at h1
  have hb := UInt8.toNat_lt (byteFrom l (q + t))
  simp only [Op2.eval, BitVec.ofNat_toNat, BitVec.setWidth_eq, toNat_ofNat_small (by omega :
    t < 2 ^ 32)]
  rw [ite_eq_right (by omega), BitVec.toNat_and, show 248 - 8 * t = 8 * (32 - (t + 1)) by omega,
    h1, show (0xff : U256).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (byteFrom l (q + t)).toNat < 2 ^ 256)]
  omega

/-- **`and(shr(8 (32 - (k + 2)), w), 0xffff)` of a payload word is its bytes `k`, `k + 1`.** -/
theorem wpair (l : List UInt8) (q k : Nat) (hk : k + 2 ≤ 32) :
    Op2.and.eval (Op2.shr.eval (BitVec.ofNat 256 (8 * (32 - (k + 2))))
      (BitVec.ofNat 256 (wordFrom l q).toNat)) (BitVec.ofNat 256 0xffff) =
      BitVec.ofNat 256 ((byteFrom l (q + k)).toNat * 256 + (byteFrom l (q + (k + 1))).toNat) := by
  apply BitVec.eq_of_toNat_eq
  have h1 := Bytes.wordFrom_shr l q (k + 2) hk
  rw [pre_succ, pre_succ] at h1
  have hb := UInt8.toNat_lt (byteFrom l (q + k))
  have hb' := UInt8.toNat_lt (byteFrom l (q + (k + 1)))
  simp only [Op2.eval, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, toNat_ofNat_small (by omega : 8 * (32 - (k + 2)) < 2 ^ 32)]
  rw [← BitVec.toNat_ushiftRight, h1, show (BitVec.ofNat 256 0xffff).toNat = 2 ^ 16 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show (byteFrom l (q + k)).toNat * 256 + (byteFrom l (q + (k + 1))).toNat <
      2 ^ 256 by omega)]
  omega

/-! ### The payload -/

/-- A byte of the left part of an append. -/
theorem byteFrom_append_left {A B : List UInt8} {x : Nat} (h : x < A.length) :
    byteFrom (A ++ B) x = byteFrom A x := by
  simp only [byteFrom, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- A byte of the right part of an append. -/
theorem byteFrom_append_right (A B : List UInt8) (x : Nat) :
    byteFrom (A ++ B) (A.length + x) = byteFrom B x := by
  simp only [byteFrom, List.getD_eq_getElem?_getD, List.getElem?_append_right
    (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- A program splits around instruction `j`. -/
theorem encodeProg_split (prog : List QInstr) (j : Nat) (hj : j < prog.length) :
    encodeProg prog = encodeProg (prog.take j) ++ (prog[j].encode ++ encodeProg (prog.drop (j + 1)))
    := by
  have e : prog = prog.take j ++ prog[j] :: prog.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  rw [congrArg encodeProg e]
  simp only [encodeProg, List.flatMap_append, List.flatMap_cons]

/-- **The payload's byte inside instruction `j`** is the instruction's encoding's. -/
theorem prog_byte (cfg : QCfg) (prog : List QInstr) (j : Nat) (hj : j < prog.length) (t : Nat)
    (ht : t < prog[j].size) :
    byteFrom (cfg.romBytes prog) (32 * cfg.pre.length + ((absAt prog j).off + t)) =
      byteFrom prog[j].encode t := by
  have hs := encodeProg_split prog j hj
  have hl := encode_length prog[j]
  rw [QCfg.romBytes, List.append_assoc, List.append_assoc, ← Bytes.words_length cfg.pre,
    byteFrom_append_right,
    byteFrom_append_left (by rw [hs]; simp only [List.length_append, absAt_off]; omega),
    hs, absAt_off, byteFrom_append_right, byteFrom_append_left (by omega)]

/-- A word read through bytes that agree is the same word. -/
theorem wordFrom_congr {l l' : List UInt8} {q q' : Nat}
    (h : ∀ k, k < 32 → byteFrom l (q + k) = byteFrom l' (q' + k)) :
    wordFrom l q = wordFrom l' q' := by
  unfold wordFrom
  exact Word.foldl_congr _ _ _ (fun k hk acc => by rw [h k (List.mem_range.mp hk)]) _

/-- **The payload's word `c` before the program** is the word given. -/
theorem pre_word (cfg : QCfg) (prog : List QInstr) (c : Nat) (hc : c < cfg.pre.length) :
    wordFrom (cfg.romBytes prog) (32 * c) = cfg.pre[c] := by
  -- Strategy: the words' bytes split around word `c`; its 32 bytes are `wordBytes`.
  have hs : cfg.pre.flatMap Bytes.wordBytes = (cfg.pre.take c).flatMap Bytes.wordBytes ++
      (Bytes.wordBytes cfg.pre[c] ++ (cfg.pre.drop (c + 1)).flatMap Bytes.wordBytes) := by
    have e : cfg.pre = cfg.pre.take c ++ cfg.pre[c] :: cfg.pre.drop (c + 1) := by
      rw [← List.drop_eq_getElem_cons hc, List.take_append_drop]
    rw [congrArg (List.flatMap Bytes.wordBytes) e]
    simp only [List.flatMap_append, List.flatMap_cons]
  have hl : ((cfg.pre.take c).flatMap Bytes.wordBytes).length = 32 * c := by
    rw [Bytes.words_length, List.length_take]; omega
  rw [← Bytes.wordFrom_wordBytes cfg.pre[c]]
  refine wordFrom_congr (fun k hk => ?_)
  rw [QCfg.romBytes, List.append_assoc, List.append_assoc, hs, List.append_assoc,
    show 32 * c + k = ((cfg.pre.take c).flatMap Bytes.wordBytes).length + k by omega,
    byteFrom_append_right, List.append_assoc,
    byteFrom_append_left (A := Bytes.wordBytes _) (by rw [Bytes.wordBytes_length]; omega),
    Nat.zero_add]

/-! ### Read-only reads at the bound -/

/-- **A read-only read at the bound is accepted** when its leading bytes lie in the region and the
    annotation is their value: the two words it touches are meaningful (`hasQ_vk`). -/
theorem romOk_q {L : Layout} {cfg : QCfg} {prog : List QInstr} (h : Fit L cfg prog) (S0 : SState)
    (d : Nat)
    {p : Nat} {o : RomOp} {w : Nat} (hl : 1 ≤ o.len ∧ o.len ≤ 32) (hp : cfg.base ≤ p)
    (hpe : p + o.len ≤ cfg.base + 32 * cfg.nrom (qlen prog))
    (hv : o.apply (wordFrom (cfg.romBytes prog) (p - cfg.base)) = BitVec.ofNat 256 w) :
    romOk L (Dh L cfg prog S0 d) (BitVec.ofNat 256 p) o w = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  have hp32 : p < 2 ^ 32 := by have := h.small; omega
  have hw : (qRom cfg prog).wordAt (p - cfg.base) = wordFrom (cfg.romBytes prog) (p - cfg.base) :=
    by rw [Rom.wordAt_eq, qRom_bytes]
  unfold romOk
  rw [h.rom]
  simp only [qRom_name, h.vk, toNat_ofNat_small hp32, hw, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hl, hp⟩, hpe⟩, hasQ_vk h S0 d _ (by omega)⟩, hasQ_vk h S0 d _ (by omega)⟩, hv⟩

end Midfall.Proofs.Coverage.Qvm
