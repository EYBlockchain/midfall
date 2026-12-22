import Midfall.Ir.Layout
import Midfall.Proofs.Yul.Word

/-!
# Midfall.Proofs.Yul.Bytes: words and bytes at a precompile call

## Purpose
A precompile reads bytes and answers bytes; the store holds words. This file proves, once, the facts
that move between the two at a call site: the bytes of a region are the bytes of its words; a word
read over bytes is a `wordFrom` of those bytes; what `copyReturn` leaves in the output region.

## Main definitions
None (the conversions `Bytes.wordBytes`, `Bytes.wordsBytes`, `Bytes.overlay` are in
`Midfall.Ir.Layout`).

## Main statements
* `Bytes.byteAt_loadWord`: byte `31 - i` of the word loaded at `p` is the memory byte at `p + i`.
* `Bytes.readBytes_words`: if memory holds the words `f j` at `p + 32 j`, the `32 n` bytes from `p`
  are `wordsBytes f n`.
* `Bytes.loadWord_eq_wordFrom`: a word loaded over bytes equal to a list's is `wordFrom` of it.
* `Bytes.loadWord_copyReturn`: after `copyReturn` of data `d` over a region holding the words `f`,
  word `i` of the region is `wordFrom (overlay d (wordsBytes f n)) (32 i)`.
* `Bytes.wordFrom_wordBytes`, `Bytes.wordBytes_inj`: a word is read back from its 32 bytes, so its
  bytes determine it; `Bytes.byteAt_eq`: a byte of a word as a base-256 digit;
  `Bytes.words_length`: the bytes of a list of words are 32 per word;
  `Bytes.overlay_same_len`: an answer of the old length replaces the old bytes.

## Proof strategy
`byteAt_loadWord`: the fold in `loadWord` after `k` steps has numeric value
`Σ_{j<k} b_j · 256^(k-1-j)` and fits in `k` bytes (`pre_lt`); a byte of it is then a quotient and a
remainder (`pre_byte`, induction on `k`). The others are list manipulations on top of it;
`wordFrom_wordBytes` reads the bytes as the memory `storeWord` writes.

## Assumptions
None.

## References
SPEC §5.1 (the store holds words). Vendored `copyReturn`, `wordFrom`, `readBytes`
(`YulSemantics/Dialect/EVMExec.lean`). Transcribed from prototype round 2, `Proto/Call/Bytes.lean`
(via round 4a).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Yul.Bytes
open YulSemantics YulSemantics.EVM Midfall.Ir Midfall.Ir.Bytes

/-- The first `k` steps of the fold `loadWord` performs, on the bytes `g`. -/
private def pre (g : Nat → UInt8) (k : Nat) : U256 :=
  (List.range k).foldl (fun acc i => (acc <<< (8 : Nat)) ||| BitVec.ofNat 256 (g i).toNat) 0

/-- One more step of the fold. -/
private theorem pre_succ (g : Nat → UInt8) (k : Nat) :
    pre g (k + 1) = (pre g k <<< (8 : Nat)) ||| BitVec.ofNat 256 (g k).toNat := by
  simp only [pre, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Shifting a word that fits in 31 bytes left by one byte and or-ing a byte in is `x·256 + b`. -/
private theorem shift_or_toNat (x : U256) (b : UInt8) (hx : x.toNat < 256 ^ 31) :
    ((x <<< (8 : Nat)) ||| BitVec.ofNat 256 b.toNat).toNat = x.toNat * 256 + b.toNat := by
  have hb : b.toNat < 256 := UInt8.toNat_lt b
  have h1 : x.toNat <<< 8 % 2 ^ 256 = x.toNat <<< 8 := by
    rw [Nat.shiftLeft_eq]; apply Nat.mod_eq_of_lt
    have : (256 : Nat) ^ 31 * 2 ^ 8 = 2 ^ 256 := by decide
    calc x.toNat * 2 ^ 8 < 256 ^ 31 * 2 ^ 8 := Nat.mul_lt_mul_of_pos_right hx (by decide)
      _ = 2 ^ 256 := this
  have h2 : b.toNat % 2 ^ 256 = b.toNat := Nat.mod_eq_of_lt (by omega)
  have hb8 : b.toNat < 2 ^ 8 := by omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, h1, h2,
    ← Nat.shiftLeft_add_eq_or_of_lt hb8, Nat.shiftLeft_eq]

/-- The fold after `k ≤ 32` steps fits in `k` bytes. -/
private theorem pre_lt (g : Nat → UInt8) : ∀ k, k ≤ 32 → (pre g k).toNat < 256 ^ k := by
  intro k
  induction k with
  | zero => intro _; show (0 : U256).toNat < 1; decide
  | succ k ih =>
      intro hk
      have h := ih (by omega)
      have h31 : (pre g k).toNat < 256 ^ 31 :=
        Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
      rw [pre_succ, shift_or_toNat _ _ h31, Nat.pow_succ]
      have hb := UInt8.toNat_lt (g k)
      have h2 : ((pre g k).toNat + 1) * 256 ≤ 256 ^ k * 256 := Nat.mul_le_mul_right 256 h
      rw [Nat.add_mul] at h2
      omega

/-- Byte `j` (from the low end) of the fold after `k ≤ 32` steps is the input byte `k - 1 - j`. -/
private theorem pre_byte (g : Nat → UInt8) :
    ∀ k, k ≤ 32 → ∀ j, j < k → (pre g k).toNat / 256 ^ j % 256 = (g (k - 1 - j)).toNat := by
  intro k
  induction k with
  | zero => intro _ j hj; omega
  | succ k ih =>
      intro hk j hj
      have h31 : (pre g k).toNat < 256 ^ 31 :=
        Nat.lt_of_lt_of_le (pre_lt g k (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
      have hb := UInt8.toNat_lt (g k)
      rw [pre_succ, shift_or_toNat _ _ h31]
      cases j with
      | zero => simp
      | succ j =>
          rw [Nat.pow_succ, Nat.mul_comm (256 ^ j) 256, ← Nat.div_div_eq_div_mul,
            show ((pre g k).toNat * 256 + (g k).toNat) / 256 = (pre g k).toNat by omega,
            ih (by omega) j (by omega), show k + 1 - 1 - (j + 1) = k - 1 - j by omega]

/-- The fold over `k + m` bytes is the fold over the first `k`, shifted by `m` bytes, plus the fold
    over the next `m`. -/
private theorem pre_add (g : Nat → UInt8) (k : Nat) : ∀ m, k + m ≤ 32 →
    (pre g (k + m)).toNat = (pre g k).toNat * 256 ^ m + (pre (fun i => g (k + i)) m).toNat := by
  intro m
  induction m with
  | zero => intro _; show _ = _ * 1 + (0 : U256).toNat; simp
  | succ m ih =>
      intro hkm
      have h1 : (pre g (k + m)).toNat < 256 ^ 31 :=
        Nat.lt_of_lt_of_le (pre_lt g _ (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : (pre (fun i => g (k + i)) m).toNat < 256 ^ 31 :=
        Nat.lt_of_lt_of_le (pre_lt _ m (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [show k + (m + 1) = k + m + 1 by omega, pre_succ, shift_or_toNat _ _ h1, ih (by omega),
        pre_succ, shift_or_toNat _ _ h2, Nat.pow_succ]
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- **The leading `k` bytes of a loaded word** depend only on the `k` memory bytes at the address:
    `loadWord m p >>> 8 (32 - k)` is the fold over those bytes. -/
theorem loadWord_shr (m : Nat → UInt8) (p k : Nat) (hk : k ≤ 32) :
    (loadWord m p >>> (8 * (32 - k))).toNat =
      ((List.range k).foldl (fun (acc : U256) i => (acc <<< (8 : Nat)) |||
        BitVec.ofNat 256 (m (p + i)).toNat) 0).toNat := by
  -- Strategy: split the 32-byte fold at `k` (`pre_add`); the tail is below `256 ^ (32 - k)`, so
  -- the shift drops exactly it.
  have hpre : loadWord m p = pre (fun j => m (p + j)) (k + (32 - k)) := by
    rw [show k + (32 - k) = 32 by omega]; rfl
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hpre, pre_add _ k _ (by omega),
    show 2 ^ (8 * (32 - k)) = 256 ^ (32 - k) by rw [Nat.pow_mul]]
  have ht := pre_lt (fun i => m (p + (k + i))) (32 - k) (by omega)
  have hpos : 0 < 256 ^ (32 - k) := Nat.pow_pos (by decide)
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt ht, Nat.zero_add]
  rfl

/-- The value of the `k ≤ 32` leading bytes of a loaded word, as a big-endian number. -/
theorem pre_toNat (g : Nat → UInt8) : ∀ k, k ≤ 32 →
    (pre g k).toNat = (List.range k).foldl (fun a i => a * 256 + (g i).toNat) 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro hk
      have h31 : (pre g k).toNat < 256 ^ 31 :=
        Nat.lt_of_lt_of_le (pre_lt g k (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [pre_succ, shift_or_toNat _ _ h31, ih (by omega), List.range_succ, List.foldl_append]
      rfl

/-- **The leading `k` bytes of a word read from a byte list**, as a number:
    `wordFrom l q >>> 8 (32 - k)` is the big-endian value of the bytes `q … q + k - 1`. -/
theorem wordFrom_shr (l : List UInt8) (q k : Nat) (hk : k ≤ 32) :
    (wordFrom l q >>> (8 * (32 - k))).toNat =
      (List.range k).foldl (fun a i => a * 256 + (byteFrom l (q + i)).toNat) 0 := by
  have hw : wordFrom l q = loadWord (fun a => byteFrom l a) q := rfl
  rw [hw, loadWord_shr _ q k hk]
  exact pre_toNat (fun i => byteFrom l (q + i)) k hk

/-- Two loaded words that agree on their `k` leading bytes agree after `>>> 8 (32 - k)`. -/
theorem loadWord_shr_congr (m m' : Nat → UInt8) (p p' k : Nat) (hk : k ≤ 32)
    (h : ∀ i, i < k → m (p + i) = m' (p' + i)) :
    loadWord m p >>> (8 * (32 - k)) = loadWord m' p' >>> (8 * (32 - k)) := by
  apply BitVec.eq_of_toNat_eq
  rw [loadWord_shr m p k hk, loadWord_shr m' p' k hk,
    Word.foldl_congr _ _ _ (fun i hi acc => by rw [h i (List.mem_range.mp hi)]) _]

/-- **Bytes of a loaded word.** Byte `31 - i` of the word loaded at `p` is the memory byte at
    `p + i`, for `i < 32`.
    * Hypothesis `hi`: outside the window the statement is false (`31 - i` truncates to 0).
    * Does not say: anything about memory outside the 32-byte window.
    * Used in: `readBytes_word`, hence every place a region's bytes are read from its words. -/
theorem byteAt_loadWord (mem : Nat → UInt8) (p i : Nat) (hi : i < 32) :
    byteAt (loadWord mem p) (31 - i) = mem (p + i) := by
  -- Strategy: `loadWord` is the fold `pre` after 32 steps; `pre_byte` reads its bytes.
  have hpre : loadWord mem p = pre (fun j => mem (p + j)) 32 := rfl
  apply UInt8.toNat_inj.mp
  rw [byteAt, UInt8.toNat_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hpre,
    show 2 ^ (8 * (31 - i)) = 256 ^ (31 - i) by rw [Nat.pow_mul],
    pre_byte _ 32 (by decide) (31 - i) (by omega), show 32 - 1 - (31 - i) = i by omega]

/-- The 32 bytes at `p` are the bytes of the word loaded there. *Used in:* `readBytes_words`. -/
theorem readBytes_word (mem : Nat → UInt8) (p : Nat) :
    readBytes mem p 32 = wordBytes (loadWord mem p) := by
  simp only [readBytes, wordBytes]
  refine List.map_congr_left (fun k hk => (byteAt_loadWord mem p k ?_).symm)
  exact List.mem_range.mp hk

/-- **Bytes of a region.** If memory holds the word `f j` at `p + 32 j` for every `j < n`, then the
    `32 n` bytes from `p` are `wordsBytes f n`.
    * Hypothesis `h`: the region holds the words (from `Rep`).
    * Used in: the call block, to turn the input region into the precompile's input bytes, and to
      describe the old content of the output region. -/
theorem readBytes_words (mem : Nat → UInt8) (p : Nat) (f : Nat → U256) :
    ∀ n, (∀ j, j < n → loadWord mem (p + 32 * j) = f j) →
      readBytes mem p (32 * n) = wordsBytes f n := by
  -- Strategy: induction on `n`; the bytes of `n + 1` words are those of `n` words followed by
  -- the 32 bytes of the last word (`List.range_add`), which `readBytes_word` gives.
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      have hsplit : readBytes mem p (32 * (n + 1)) =
          readBytes mem p (32 * n) ++ readBytes mem (p + 32 * n) 32 := by
        simp only [readBytes, Nat.mul_succ, List.range_add, List.map_append, List.map_map]
        congr 1
      rw [hsplit, ih (fun j hj => h j (by omega)), readBytes_word, h n (by omega)]
      simp [wordsBytes, List.range_succ, List.flatMap_append]

/-- One more word appends its 32 bytes. -/
theorem wordsBytes_succ (f : Nat → U256) (n : Nat) :
    wordsBytes f (n + 1) = wordsBytes f n ++ wordBytes (f n) := by
  simp [wordsBytes, List.range_succ, List.flatMap_append]

/-- The length of `wordsBytes f n` is `32 n`. -/
theorem wordsBytes_length (f : Nat → U256) (n : Nat) : (wordsBytes f n).length = 32 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wordsBytes_succ, List.length_append, ih]; simp [wordBytes]; omega

/-- Byte `j` of an overlay, inside the old bytes: the new byte if there is one, else the old. -/
theorem overlay_getD (new old : List UInt8) (j : Nat) (hj : j < old.length) :
    (overlay new old).getD j 0 = if j < new.length then new.getD j 0 else old.getD j 0 := by
  simp only [overlay]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

/-- **A word over known bytes.** If the 32 bytes at `p` are the bytes `q, …, q + 31` of the list `l`
    (zero past its end), the word loaded at `p` is `wordFrom l q`. *Used in:* `loadWord_copyReturn`.
-/
theorem loadWord_eq_wordFrom (mem : Nat → UInt8) (p : Nat) (l : List UInt8) (q : Nat)
    (h : ∀ k, k < 32 → mem (p + k) = byteFrom l (q + k)) : loadWord mem p = wordFrom l q := by
  unfold loadWord wordFrom
  exact Word.foldl_congr _ _ _ (fun k hk acc => by rw [h k (List.mem_range.mp hk)]) _

/-- The byte `j` of `wordsBytes f n` is byte `31 - j % 32` of word `j / 32`. -/
theorem wordsBytes_getD (f : Nat → U256) :
    ∀ n j, j < 32 * n → (wordsBytes f n).getD j 0 = byteAt (f (j / 32)) (31 - j % 32) := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
      intro j hj
      have hlen := wordsBytes_length f n
      rw [wordsBytes_succ]
      by_cases hjn : j < 32 * n
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
        exact ih j hjn
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
        simp only [wordBytes, List.getElem?_map,
            List.getElem?_range (show j - 32 * n < 32 by omega),
          Option.map_some, Option.getD_some]
        rw [show j / 32 = n by omega, show j % 32 = j - 32 * n by omega]

/-- **The output region after a call.** Suppose the region of `n` words at `p` holds the words `f`
    (bytes `p … p + 32 n - 1`), and `copyReturn` copies the return data `d` into it with size
    `32 n`. Then word `i < n` of the region is `wordFrom (overlay d (wordsBytes f n)) (32 i)`.
    * Hypothesis `h`: the region held the words `f` before. Without it the bytes beyond `d` are
      unknown and no word-level statement is possible when `d` is shorter than the region.
    * Does not say: anything outside the region (`copyReturn` leaves it alone by definition).
    * Used in: the call block lemmas, for the success case with any answer length. -/
theorem loadWord_copyReturn (mem : Nat → UInt8) (p n : Nat) (f : Nat → U256) (d : List UInt8)
    (h : ∀ j, j < n → loadWord mem (p + 32 * j) = f j) (i : Nat) (hi : i < n) :
    loadWord (copyReturn mem p (32 * n) d) (p + 32 * i) =
      wordFrom (overlay d (wordsBytes f n)) (32 * i) := by
  -- Strategy: byte by byte (`loadWord_eq_wordFrom`). A byte the copy wrote is `d`'s byte; a byte
  -- it did not write is the old byte, which `byteAt_loadWord` reads from the old word `f`.
  refine loadWord_eq_wordFrom _ _ _ _ (fun k hk => ?_)
  have hlen := wordsBytes_length f n
  have hj : 32 * i + k < 32 * n := by omega
  simp only [copyReturn, byteFrom]
  rw [overlay_getD _ _ _ (by rw [hlen]; exact hj)]
  by_cases hd : 32 * i + k < d.length
  · rw [ite_eq_left (by omega), ite_eq_left hd]; congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right hd, wordsBytes_getD f n _ hj,
      show (32 * i + k) / 32 = i by omega, show (32 * i + k) % 32 = k by omega, ← h i hi,
      byteAt_loadWord _ _ _ hk]

/-- `copyReturn` leaves every byte outside `[p, p + size)` unchanged. *Used in:* the memory frame of
    the call block. -/
theorem copyReturn_outside (mem : Nat → UInt8) (p size : Nat) (d : List UInt8) (a : Nat)
    (ha : ¬ (p ≤ a ∧ a < p + size)) : copyReturn mem p size d a = mem a := by
  simp only [copyReturn]
  rw [ite_eq_right (by omega)]

/-! ### Words from their bytes -/

/-- Reading back the 32 bytes of a word gives the word: `wordFrom (wordBytes w) 0 = w`. Used by
    `wordBytes_inj` and by `scalar_inv`'s link to the field inverse
    (`Midfall.Proofs.Algebra.si_inv_link`). -/
theorem wordFrom_wordBytes (w : U256) : wordFrom (wordBytes w) 0 = w := by
  -- Strategy: `wordFrom` of a list is the load of the memory holding it; the list is what
  -- `storeWord` writes at 0, and a load reads back a store.
  have : wordFrom (wordBytes w) 0 = loadWord (fun i => (wordBytes w).getD i 0) 0 := rfl
  rw [this]
  refine (Word.loadWord_congr _ (storeWord (fun _ => 0) 0 w) 0 fun i hi => ?_).trans
    (Word.loadWord_storeWord_same _ 0 w)
  simp [wordBytes, storeWord, hi, List.getD_eq_getElem?_getD]

/-- **The 32 bytes of a word determine it.** Used by `Midfall.Proofs.Lowering.block_returns_iff`,
    which identifies the returned word from the returned bytes. -/
theorem wordBytes_inj {a b : U256} (h : wordBytes a = wordBytes b) : a = b := by
  rw [← wordFrom_wordBytes a, ← wordFrom_wordBytes b, h]

/-- Byte `k` of a word, counted from the least significant, as a number: the base-256 digit `k`.
    Used by the specification-side encoding of words (`Midfall.Proofs.Algebra.wordBytes_eq`). -/
theorem byteAt_eq (w : U256) (k : Nat) :
    byteAt w k = Nat.toUInt8 (w.toNat / 256 ^ k % 256) := by
  apply UInt8.toNat.inj
  simp [byteAt, Nat.toUInt8, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- An answer as long as the old bytes replaces them all. Used by `scalar_inv`'s link to the field
    inverse, where the precompile answers 32 bytes over a 32-byte output. -/
theorem overlay_same_len (new old : List UInt8) (h : new.length = old.length) :
    overlay new old = new := by
  apply List.ext_getElem (by simp [overlay, h])
  intro i h1 h2
  simp [overlay, show i < new.length by simpa [overlay, h] using h1,
    List.getD_eq_getElem?_getD]

/-- A word has 32 bytes. -/
theorem wordBytes_length (w : U256) : (wordBytes w).length = 32 := by simp [wordBytes]

/-- The bytes of a list of words are 32 per word. -/
theorem words_length (ws : List U256) : (ws.flatMap wordBytes).length = 32 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [List.flatMap_cons, List.length_append, ih, wordBytes_length]; simp; omega

end Midfall.Proofs.Yul.Bytes
