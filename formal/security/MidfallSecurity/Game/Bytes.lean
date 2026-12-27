import Midfall.Reference.Common.Codec

/-!
# Game.Bytes: the byte facts the chain bookkeeping uses

## What this file is
Four facts about byte strings: a digest encodes to exactly 32 bytes, the encoding is injective,
two concatenations whose left parts have the same size split the same way, and the empty array is
a left unit.

## What it is for
`Game/Experiment.lean` reads the first 32 bytes of a hash query to find the earlier answer that
it extends (`infoOf`), and the chain-collision count pins an answer from the bytes of a query.

## Where it sits
Imports `Midfall.Reference.Common.Codec` only (for `wordToBytesBE`, `bytesToWordBE`). Imported
by `Game/Experiment.lean`.

## The main declarations
`size_wordToBytesBE`, `wordToBytesBE_injective`, `append_cancel_of_size`, `empty_append_bytes`.

## How to read it
`Bytes = ByteArray`; `++` is `ByteArray.append`.

## What it does not do
Nothing about the hash.
-/

set_option autoImplicit false

namespace Midfall.Security.Game

open Midfall

/-- **The low-first emitter writes `len` bytes.** Run from an accumulator `acc`, the loop of
    `natToBytesLowFirst` returns `acc` followed by exactly `len` bytes, whatever the value `n`.
    Used by `size_wordToBytesBE`. (The same fact is `natToBytesLowFirst_size` in
    `Midfall.Spec.Assumptions.Codec`, which this file does not import.)

    Proof: induction on `len`, for every value and accumulator; one step is one
    `ByteArray.push`. -/
private theorem size_natToBytesLowFirst_go : ∀ (len n : ℕ) (acc : Bytes),
    (natToBytesLowFirst.go n len acc).size = acc.size + len
  | 0, _, _ => rfl
  | k + 1, n, acc => by
      show (natToBytesLowFirst.go (n / 256) k (acc.push (Nat.toUInt8 (n % 256)))).size = _
      rw [size_natToBytesLowFirst_go k, ByteArray.size_push]
      omega

/-- **A digest encodes to 32 bytes.**
    * In words: `wordToBytesBE w` has exactly 32 bytes.
    * Hypotheses: none.
    * Does not say: which bytes.
    * Proof: the emitter's loop pushes one byte per step, 32 steps (`size_natToBytesLowFirst_go`);
      the big-endian encoder only reverses that array, which keeps its length. -/
theorem size_wordToBytesBE (w : H256) : (wordToBytesBE w).size = 32 := by
  -- 1. `wordToBytesBE w` is the array of the reversed list of the low-first bytes; its size is the
  --    length of that list (`List.size_toArray`, `List.length_reverse`, `Array.length_toList`),
  --    that is the size of the low-first bytes.
  -- 2. The low-first emitter started from the empty array writes 32 bytes
  --    (`size_natToBytesLowFirst_go` at `len = 32`).
  show (ByteArray.mk (natToBytesLowFirst w.toNat 32).data.toList.reverse.toArray).size = 32
  rw [← ByteArray.size_data]
  show (natToBytesLowFirst w.toNat 32).data.toList.reverse.toArray.size = 32
  rw [List.size_toArray, List.length_reverse, Array.length_toList, ByteArray.size_data]
  -- 2.
  exact size_natToBytesLowFirst_go 32 w.toNat Bytes.empty

/-- **The digest encoding is injective.**
    * In words: two digests with the same 32 big-endian bytes are equal.
    * Hypotheses: none.
    * Does not say: anything about other encodings.
    * Proof: `bytesToWordBE_wordToBytesBE` is a left inverse. -/
theorem wordToBytesBE_injective : Function.Injective wordToBytesBE :=
  Function.LeftInverse.injective bytesToWordBE_wordToBytesBE

/-- **Concatenations split at a common size.**
    * In words: if `u ++ r = v ++ r'` and `u`, `v` have the same size, then `u = v` and `r = r'`.
    * Hypotheses: `h`, the sizes agree.
    * Does not say: anything when the sizes differ.
    * Proof: on the underlying arrays, `Array.append_inj`. -/
theorem append_cancel_of_size {u v r r' : Bytes} (h : u.size = v.size) (he : u ++ r = v ++ r') :
    u = v ∧ r = r' := by
  -- 1. Pass to the underlying arrays: `ByteArray.data_append` turns `he` into an equation of
  --    `Array` concatenations, and `ByteArray.size_data` turns `h` into one of array sizes.
  -- 2. `Array.append_inj` splits it; `ByteArray.ext` comes back to byte arrays.
  have hd : u.data ++ r.data = v.data ++ r'.data := by
    rw [← ByteArray.data_append, ← ByteArray.data_append, he]
  -- 2.
  obtain ⟨h1, h2⟩ := Array.append_inj hd (by rw [ByteArray.size_data, ByteArray.size_data, h])
  exact ⟨ByteArray.ext h1, ByteArray.ext h2⟩

/-- **The empty array is a left unit.**
    * In words: `ByteArray.empty ++ b = b`.
    * Hypotheses: none.
    * Does not say: anything else.
    * Proof: the core lemma `ByteArray.empty_append`. -/
theorem empty_append_bytes (b : Bytes) : ByteArray.empty ++ b = b :=
  ByteArray.empty_append

end Midfall.Security.Game
