import Proto.Mem.Basic

/-!
# Proto.Call.Bytes: words and bytes at a precompile call

(Copied verbatim from round 2, `formal/prototype-call/Proto/Call/Bytes.lean`, for the merge.)

## Purpose
A precompile reads bytes and answers bytes; the store holds words. This file proves, once, the
three facts that move between the two at a call site: the bytes of a region are the bytes of
its words; a word read over bytes is a `wordFrom` of those bytes; what `copyReturn` leaves in the
output region. Layer: Slots (SPEC §3, the three byte-level lemmas proved once).

## Main definitions
* `wordBytes w`: the 32 big-endian bytes of `w`.
* `wordsBytes f n`: the bytes of the words `f 0, …, f (n-1)`, concatenated.
* `overlay new old`: the bytes `old` with a prefix replaced by `new` (as long as `old`), the
  result of copying return data `new` over the region holding `old`.

## Main statements
* `byteAt_loadWord`: byte `31 - i` of the word loaded at `p` is the memory byte at `p + i`.
* `readBytes_words`: if memory holds the words `f j` at `p + 32 j`, the `32 n` bytes from `p`
  are `wordsBytes f n`.
* `loadWord_eq_wordFrom`: a word loaded over bytes equal to a list's bytes is `wordFrom` of it.
* `loadWord_copyReturn`: after `copyReturn` of data `d` over a region holding the words `f`,
  word `i` of the region is `wordFrom (overlay d (wordsBytes f n)) (32 i)`.

## Proof strategy
`byteAt_loadWord`: the fold in `loadWord` after `k` steps has numeric value
`Σ_{j<k} b_j · 256^(k-1-j)` and fits in `k` bytes (`prefix_toNat`, `prefix_lt`); a byte of it is
then a quotient and a remainder (`prefix_byte`, induction on `k`). The other three are list
manipulations on top of it.

## Assumptions
None.

## References
SPEC §5.1 (store holds words), §5.4 (deferred failure). Vendored `copyReturn`, `finishCall`,
`wordFrom`, `readBytes` in `vendor/yul-semantics/YulSemantics/Dialect/EVMExec.lean`. The earlier
project proved `byteAt_loadWord` as `Midfall/Compiler/Optimized/Copy.lean` `byte_at` through
`qFoldBytes`; this is a shorter standalone proof.
-/
set_option autoImplicit false

namespace Proto.Bytes
open YulSemantics YulSemantics.EVM

/-- The 32 big-endian bytes of a word: byte 0 is the most significant. -/
def wordBytes (w : U256) : List UInt8 := (List.range 32).map fun k => byteAt w (31 - k)

/-- The bytes of the `n` words `f 0, …, f (n-1)`, in order: what memory holds where a region
    holds these words. -/
def wordsBytes (f : Nat → U256) (n : Nat) : List UInt8 := (List.range n).flatMap fun j => wordBytes (f j)

/-- `old` with its first `min new.length old.length` bytes replaced by those of `new`. It has the
    length of `old`. This is what `copyReturn` leaves in an output region of `old.length` bytes. -/
def overlay (new old : List UInt8) : List UInt8 :=
  (List.range old.length).map fun j => if j < new.length then new.getD j 0 else old.getD j 0

/-- The first `k` steps of the fold `loadWord` performs, on the bytes `g`. -/
private def pre (g : Nat → UInt8) (k : Nat) : U256 :=
  (List.range k).foldl (fun acc i => (acc <<< (8 : Nat)) ||| BitVec.ofNat 256 (g i).toNat) 0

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
    * Used in: the call block, to turn the input region into the precompile's input bytes, and
      to describe the old content of the output region. -/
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

/-- **A word over known bytes.** If the 32 bytes at `p` are the bytes `q, …, q + 31` of the list
    `l` (zero past its end), the word loaded at `p` is `wordFrom l q`.
    *Used in:* `loadWord_copyReturn`. -/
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
        simp only [wordBytes, List.getElem?_map, List.getElem?_range (show j - 32 * n < 32 by omega),
          Option.map_some, Option.getD_some]
        rw [show j / 32 = n by omega, show j % 32 = j - 32 * n by omega]

/-- **The output region after a call.** Suppose the region of `n` words at `p` holds the words
    `f` (bytes `p … p + 32 n - 1`), and `copyReturn` copies the return data `d` into it with size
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

/-- `copyReturn` leaves every byte outside `[p, p + size)` unchanged. *Used in:* the memory frame
    of the call block. -/
theorem copyReturn_outside (mem : Nat → UInt8) (p size : Nat) (d : List UInt8) (a : Nat)
    (ha : ¬ (p ≤ a ∧ a < p + size)) : copyReturn mem p size d a = mem a := by
  simp only [copyReturn]
  rw [ite_eq_right (by omega)]

end Proto.Bytes
