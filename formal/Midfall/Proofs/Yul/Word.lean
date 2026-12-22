import YulSemantics

/-!
# Midfall.Proofs.Yul.Word: words in byte memory, and states that agree on what matters

## Purpose
The byte-level facts about `loadWord`/`storeWord` that the lowering proofs use, and the relation
`Same` (two machine states agree on memory, call environment and halting; `activeWords`, which
`mload` moves, is ignored).

## Main definitions
* `Same`: agreement on memory, environment and halting.
* `Rejected`: the state halted by `revert` with empty data.

## Main statements
* `Word.loadWord_congr`: a word depends only on its 32 bytes.
* `Word.loadWord_storeWord_same`, `Word.loadWord_storeWord_disjoint`: read after write.
* `same_touch`, `toNat_ofNat_small`, `toNat_ofNat_lt`: `mload`'s bookkeeping and address round
  trips. `ofNat_inj_lt`, `bv_add`, `bv_sub`: words of numbers are compared, added and subtracted
  as numbers.

## Proof strategy
Byte decomposition of a word (`Word.reassemble`); unfolding.

## Assumptions
None.

## References
SPEC §4 (the Yul layer). Transcribed from prototype round 1, `Proto/Engine/Word.lean` (itself
trimmed from the earlier project's `Midfall/Yul/Word.lean`) and `Proto/Blocks/Value.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Yul
open YulSemantics YulSemantics.EVM

/-- Two states agree on everything the lowering invariant talks about: memory, call environment and
    halting flag. `activeWords` (the `msize` counter) is deliberately left out: `mload` moves it. -/
def Same (st st' : EvmState) : Prop :=
  st'.memory = st.memory ∧ st'.env = st.env ∧ st'.halted = st.halted

/-- `Same` is reflexive. -/
theorem Same.refl (st : EvmState) : Same st st := ⟨rfl, rfl, rfl⟩

/-- `Same` is transitive. *Used in:* the argument-list rules, which chain evaluations. -/
theorem Same.trans {a b c : EvmState} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- `Same` is symmetric. *Used in:* `EOk.call`, which moves the anchor of an evaluation. -/
theorem Same.symm {a b : EvmState} (h : Same a b) : Same b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- Touching memory only changes `activeWords`. -/
theorem same_touch (st : EvmState) (p n : Nat) : Same st (touchMemory st p n) := ⟨rfl, rfl, rfl⟩

/-- A small address survives the round trip through a word. -/
theorem toNat_ofNat_small {a : Nat} (h : a < 2 ^ 32) : (BitVec.ofNat 256 a).toNat = a := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- A number below `2^256` survives the round trip through a word. -/
theorem toNat_ofNat_lt {a : Nat} (h : a < 2 ^ 256) : (BitVec.ofNat 256 a).toNat = a := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- Two numbers below `2^256` with the same word are equal. -/
theorem ofNat_inj_lt {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    BitVec.ofNat 256 a = BitVec.ofNat 256 b ↔ a = b :=
  ⟨fun h => by rw [← toNat_ofNat_lt ha, h, toNat_ofNat_lt hb], fun h => by rw [h]⟩

/-- Addition of words is addition of numbers. -/
theorem bv_add (a b : Nat) : BitVec.ofNat 256 a + BitVec.ofNat 256 b = BitVec.ofNat 256 (a + b) :=
  BitVec.ofNat_add_ofNat a b

/-- Subtraction without wrap. -/
theorem bv_sub {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 256 a - BitVec.ofNat 256 b = BitVec.ofNat 256 (a - b) := by
  have e : BitVec.ofNat 256 a = BitVec.ofNat 256 (a - b) + BitVec.ofNat 256 b := by
    rw [BitVec.ofNat_add_ofNat, Nat.sub_add_cancel h]
  rw [e, BitVec.add_sub_cancel]

/-- The run was rejected: halted by `revert` with empty return data (`revert(0, 0)`). -/
def Rejected (st : EvmState) : Prop := st.halted = some (.revert, [])

namespace Word

/-- Two folds whose step functions agree on the list's elements are equal. -/
theorem foldl_congr {α β : Type} (f g : α → β → α) (l : List β)
    (h : ∀ x ∈ l, ∀ a, f a x = g a x) : ∀ init, List.foldl f init l = List.foldl g init l := by
  induction l with
  | nil => intro init; rfl
  | cons b t ih =>
      intro init
      rw [List.foldl_cons, List.foldl_cons, ih (fun x hx a => h x (List.mem_cons_of_mem b hx) a)]
      rw [h b (by simp) init]

/-- `2^8 = 256`. -/
private theorem pow8 : (2 : Nat) ^ 8 = 256 := by decide

/-- Dropping the low byte and putting it back: `byteAt` of a shifted word is `byteAt` one index
    further along. -/
theorem byteAt_shiftRight8 (v : U256) (k : Nat) : byteAt (v >>> 8) k = byteAt v (k + 1) := by
  have h : (v >>> 8) >>> (8 * k) = v >>> (8 * (k + 1)) := by
    refine BitVec.eq_of_toNat_eq ?_
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow8]
    rw [Nat.div_div_eq_div_mul]
    exact congrArg (fun t : Nat => BitVec.toNat v / t)
      (by rw [show (256 : Nat) = 2 ^ 8 from by decide, ← Nat.pow_add]; congr 1; omega)
  show UInt8.ofNat ((v >>> 8) >>> (8 * k)).toNat = UInt8.ofNat (v >>> (8 * (k + 1))).toNat
  rw [h]

/-- The low byte of a word, as a `Nat`. -/
theorem byteAt_zero_toNat (v : U256) : (byteAt v 0).toNat = v.toNat % 256 := by
  show (UInt8.ofNat ((v >>> 0).toNat)).toNat = _
  rw [BitVec.ushiftRight_zero, UInt8.toNat_ofNat', pow8]

/-- The arithmetic fact the reassembly rests on: a word is its top part shifted up by 8 or'd with
    its low byte. `Nat.shiftLeft_add_eq_or_of_lt` is what makes the `|||` an addition. -/
theorem lowByte_or_rest (v : U256) :
    (v >>> 8) <<< 8 ||| BitVec.ofNat 256 (v.toNat % 256) = v := by
  refine BitVec.eq_of_toNat_eq ?_
  have h1 : BitVec.toNat v >>> 8 <<< 8 % 2 ^ 256 = BitVec.toNat v >>> 8 <<< 8 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by
        simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, pow8]
        exact Nat.div_mul_le_self _ _) (BitVec.isLt v))
  have h2 : BitVec.toNat v % 256 % 2 ^ 256 = BitVec.toNat v % 256 :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 256))
      (by decide : 256 ≤ 2 ^ 256))
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, h1, h2,
    ← Nat.shiftLeft_add_eq_or_of_lt (b_lt := Nat.mod_lt _ (by decide : 0 < 256))]
  have key : ∀ a : Nat, a >>> 8 <<< 8 + a % 256 = a := by
    intro a
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, pow8]
    rw [Nat.mul_comm (a / 256) 256]
    exact Nat.div_add_mod a 256
  exact key _

/-- **Big-endian reassembly.** If `v` fits in `n` bytes, folding the bytes `byteAt v (n-1-i)` - most
    significant first - rebuilds `v`. -/
theorem reassemble (n : Nat) : ∀ (v : U256), v.toNat < 256 ^ n →
    (List.range n).foldl (fun (acc : U256) i =>
      (acc <<< 8) ||| BitVec.ofNat 256 (byteAt v (n - 1 - i)).toNat) (0 : U256) = v := by
  induction n with
  | zero =>
      intro v hv
      rw [List.range_zero, List.foldl_nil]
      refine BitVec.eq_of_toNat_eq ?_
      have : v.toNat < 1 := by rw [Nat.pow_zero] at hv; exact hv
      have h0 : BitVec.toNat (0 : U256) = 0 := rfl
      omega
  | succ n ih =>
      intro v hv
      have hv' : (v >>> 8).toNat < 256 ^ n := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow8]
        have := hv
        rw [Nat.pow_add, Nat.pow_one] at this
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr this
      have hidx : ∀ i, i < n → n - 1 - i + 1 = n - i := by
        intro i hi; omega
      have fold_eq : (List.range n).foldl (fun (acc : U256) i =>
            (acc <<< 8) ||| BitVec.ofNat 256 (byteAt v (n - i)).toNat) (0 : U256)
          = (List.range n).foldl (fun (acc : U256) i =>
            (acc <<< 8) ||| BitVec.ofNat 256 (byteAt (v >>> 8) (n - 1 - i)).toNat) (0 : U256) :=
        foldl_congr _ _ _ (fun (i : Nat) (hi : i ∈ List.range n) (acc : U256) =>
          congrArg (fun x : UInt8 => (acc : U256) <<< 8 ||| BitVec.ofNat 256 x.toNat)
            (by have h := byteAt_shiftRight8 v (n - 1 - i)
                rw [hidx i (List.mem_range.mp hi)] at h
                exact h.symm)) _
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Nat.add_sub_cancel_right, Nat.sub_self]
      rw [fold_eq, ih (v >>> 8) hv', byteAt_zero_toNat]
      exact lowByte_or_rest v

/-- Two byte maps that agree on the 32-byte window at `p` load the same word. -/
theorem loadWord_congr (f g : Nat → UInt8) (p : Nat)
    (h : ∀ i, i < 32 → f (p + i) = g (p + i)) : loadWord f p = loadWord g p := by
  unfold loadWord
  refine foldl_congr _ _ _ (fun i hi acc =>
    congrArg (fun x : UInt8 => (acc : U256) <<< 8 ||| BitVec.ofNat 256 x.toNat)
      (h i (List.mem_range.mp hi))) _

/-- **Read back what an mstore wrote.** The word loaded at the address an mstore wrote to IS the
    stored word, whatever the rest of memory was. -/
theorem loadWord_storeWord_same (mem : Nat → UInt8) (p : Nat) (v : U256) :
    loadWord (storeWord mem p v) p = v := by
  have pt : ∀ i ∈ List.range 32, storeWord mem p v (p + i) = byteAt v (31 - i) := by
    intro i hi
    have : i < 32 := List.mem_range.mp hi
    show (if p ≤ p + i ∧ p + i < p + 32 then byteAt v (31 - (p + i - p)) else mem (p + i))
      = byteAt v (31 - i)
    simp [this]
  unfold loadWord
  have hfold : (List.range 32).foldl (fun (acc : U256) i =>
        acc <<< 8 ||| BitVec.ofNat 256 (storeWord mem p v (p + i)).toNat) (0 : U256)
      = (List.range 32).foldl (fun (acc : U256) i =>
        acc <<< 8 ||| BitVec.ofNat 256 (byteAt v (31 - i)).toNat) (0 : U256) :=
    foldl_congr _ _ _ (fun (i : Nat) (hi : i ∈ List.range 32) (acc : U256) =>
      congrArg (fun x : UInt8 => (acc : U256) <<< 8 ||| BitVec.ofNat 256 x.toNat) (pt i hi)) _
  rw [hfold]
  exact reassemble 32 v
    (by rw [show (256 : Nat) ^ 32 = 2 ^ 256 from by decide]; exact BitVec.isLt v)

/-- **A write outside the window is invisible to the read.** For disjoint 32-byte windows, loading
    after storing equals loading before. -/
theorem loadWord_storeWord_disjoint (mem : Nat → UInt8) (p q : Nat) (v : U256)
    (h : q + 32 ≤ p ∨ p + 32 ≤ q) : loadWord (storeWord mem p v) q = loadWord mem q := by
  unfold loadWord
  refine foldl_congr _ _ _ (fun (i : Nat) (hi : i ∈ List.range 32) (acc : U256) =>
    congrArg (fun x : UInt8 => (acc : U256) <<< 8 ||| BitVec.ofNat 256 x.toNat) ?_) _
  have : i < 32 := List.mem_range.mp hi
  show (if p ≤ q + i ∧ q + i < p + 32 then byteAt v (31 - (q + i - p)) else mem (q + i)) = mem (q +
      i)
  have hnot : ¬ (p ≤ q + i ∧ q + i < p + 32) := by
    rcases h with hq | hp
    · omega
    · omega
  rw [ite_eq_right hnot]

end Word

end Midfall.Proofs.Yul
