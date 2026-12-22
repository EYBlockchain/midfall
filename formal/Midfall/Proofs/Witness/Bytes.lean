import Midfall.Proofs.Witness.Curves
import Midfall.Proofs.Algebra.Stages.Opening.CallsMsm

/-!
# Midfall.Proofs.Witness.Bytes: the 128-byte and 256-byte forms of points, read and written

## Purpose
The byte model of the curve precompiles (`Midfall/Spec/Externals.lean`) reads and writes points as
padded big-endian coordinates. The witness for the six assumptions needs both round trips: what the
model wrote it reads back, and what it read it writes back byte for byte. The project proves the
first for the first group (`g1Of_pointBytes`); this file adds the second, and both for the second
group. It has no curve in it.

## Main definitions
None. "Canonical" is `Canon₁`, `Canon₂` of `Curves.lean`: every coordinate is below `blsP`.

## Main statements
* `coordBytes_of_read`: a 64-byte string that is read as `x` is the padded form of `x`.
* `g1PointBytes_size`, `g1PointBytes_of_read`: the same for a point of the first group.
* `g2PointBytes_size`, `g2Of_pointBytes`, `g2PointBytes_of_read`: both round trips for the second.
* `g2NegEip_pointBytes`: the negation of the generator, on the bytes of a canonical point.

## Proof strategy
Writing back: `natToBytesLE_bytesToNatLE` of the project, on the reversed string, gives the
big-endian round trip at every width (`natToBytesBE_bytesToNatBE`). A string is the concatenation of
its windows of 64 bytes (`slice_append_slice`), and each window is one coordinate. Reading: the
windows of a concatenation are its pieces (`bytesSlice_mid` of the project).

## Assumptions
None.

## References
`Midfall/Spec/Externals.lean` (the model); EIP-2537, "Fine points and encoding of base elements".
-/

set_option autoImplicit false

namespace Midfall.Witness

open Midfall Midfall.Assumptions Midfall.Yul Midfall.Proofs.Algebra.Stages
open Midfall.Lowering (natToBytesBE_size)

/-! ### Windows -/

/-- A window of `n` bytes that fits has `n` bytes. By the size of an extract. -/
theorem slice_size (b : Bytes) (i n : ℕ) (h : i + n ≤ b.size) : (bytesSlice b i n).size = n := by
  have h' : i + n ≤ b.data.size := h
  show (b.data.extract (min i b.data.size) (min (i + n) b.data.size)).size = n
  rw [Array.size_extract]
  omega

/-- Two windows side by side are one window. By the same fact on extracts of arrays. -/
theorem slice_append_slice (b : Bytes) (i n m : ℕ) (h : i + n + m ≤ b.size) :
    bytesSlice b i n ++ bytesSlice b (i + n) m = bytesSlice b i (n + m) := by
  have h' : i + n + m ≤ b.data.size := h
  rw [← bytesAppend_eq_append]
  apply ByteArray.ext
  show b.data.extract (min i b.data.size) (min (i + n) b.data.size) ++
      b.data.extract (min (i + n) b.data.size) (min (i + n + m) b.data.size) =
    b.data.extract (min i b.data.size) (min (i + (n + m)) b.data.size)
  rw [Array.extract_append_extract]
  congr 1 <;> omega

/-- The window of all the bytes is the string. By the same fact on extracts of arrays. -/
theorem slice_whole (b : Bytes) (n : ℕ) (h : b.size = n) : bytesSlice b 0 n = b := by
  subst h
  apply ByteArray.ext
  show b.data.extract (min 0 b.data.size) (min (0 + b.data.size) b.data.size) = b.data
  rw [Nat.zero_min, Nat.zero_add, Nat.min_self]
  exact Array.extract_eq_self_of_le (Nat.le_refl _)

/-! ### One coordinate -/

/-- **Writing back what was read, big-endian, at the width of the string.** By the little-endian
    fact of the project on the reversed string. -/
theorem natToBytesBE_bytesToNatBE (b : Bytes) : natToBytesBE (bytesToNatBE b) b.size = b := by
  set c : Bytes := ByteArray.mk b.data.toList.reverse.toArray with hc
  have hs : c.size = b.size := by rw [ByteArray.size, ByteArray.size]; simp
  have hv : bytesToNatLE c = bytesToNatBE b := by
    unfold bytesToNatLE
    apply congrArg bytesToNatBE
    apply ByteArray.ext
    simp [hc]
  have h := natToBytesLE_bytesToNatLE c
  rw [hv, hs] at h
  apply ByteArray.ext
  show ((natToBytesLE (bytesToNatBE b) b.size).data.toList.reverse).toArray = b.data
  rw [h]
  simp [hc]

/-- **A 64-byte string that is read as `x` is the padded form of `x`**, and `x` is below the
    modulus. The reader takes the number of the string, so this is the round trip above. -/
theorem coordBytes_of_read {b : Bytes} {x : ℕ} (hs : b.size = 64) (h : fpCoordOf? b = some x) :
    x < blsP ∧ fpCoordBytes x = b := by
  have ht : bytesTake b 0 (fpPadBytes + fpBytes) = some b := by
    rw [show fpPadBytes + fpBytes = 64 from rfl, bytesTake_slice b 0 64 (by omega),
      slice_whole b 64 hs]
  rw [fpCoordOf?, ht] at h
  dsimp only at h
  split at h
  · rename_i hx
    cases h
    have hb := natToBytesBE_bytesToNatBE b
    rw [hs] at hb
    exact ⟨hx, (fpCoordBytes_eq _ hx).trans hb⟩
  · cases h

/-! ### A point of the first group -/

/-- A canonical point is written with 128 bytes: two coordinates of 64. -/
theorem g1PointBytes_size {P : AffinePt ℕ} (h : Canon₁ P) : (g1PointBytes P).size = 128 := by
  rw [g1PointBytes_eq P h, ByteArray.size_append, natToBytesBE_size, natToBytesBE_size]

/-- **128 bytes that are read as `P` are the bytes of `P`**, and `P` is canonical. The string is its
    two windows of 64 bytes, and each is one coordinate. -/
theorem g1PointBytes_of_read {b : Bytes} {P : AffinePt ℕ} (hs : b.size = 128)
    (h : g1Of? b = some P) : Canon₁ P ∧ g1PointBytes P = b := by
  unfold g1Of? at h
  split at h
  · rename_i x y hx hy
    cases h
    obtain ⟨x1, x2⟩ := coordBytes_of_read (slice_size b 0 64 (by omega)) hx
    obtain ⟨y1, y2⟩ := coordBytes_of_read (slice_size b 64 64 (by omega)) hy
    refine ⟨⟨x1, y1⟩, ?_⟩
    rw [g1PointBytes, bytesAppend_eq_append]
    dsimp only
    rw [x2, y2, slice_append_slice b 0 64 64 (by omega), slice_whole b _ hs]
  · cases h

/-! ### A point of the second group -/

/-- A point is written as its four coordinates in a row. By unfolding the fold of the model. -/
theorem g2PointBytes_eq (P : AffinePt (ℕ × ℕ)) : g2PointBytes P =
    fpCoordBytes P.1.1 ++ (fpCoordBytes P.1.2 ++ (fpCoordBytes P.2.1 ++ fpCoordBytes P.2.2)) := by
  simp only [g2PointBytes, List.foldl_cons, List.foldl_nil, bytesAppend_eq_append]
  rw [show Bytes.empty = ByteArray.empty from rfl, ByteArray.empty_append, ByteArray.append_assoc,
    ByteArray.append_assoc]

/-- A canonical coordinate is written with 64 bytes. -/
theorem fpCoordBytes_size {x : ℕ} (h : x < blsP) : (fpCoordBytes x).size = 64 := by
  rw [fpCoordBytes_eq x h, natToBytesBE_size]

/-- A canonical point is written with 256 bytes: four coordinates of 64. -/
theorem g2PointBytes_size {P : AffinePt (ℕ × ℕ)} (h : Canon₂ P) :
    (g2PointBytes P).size = 256 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  simp only [g2PointBytes_eq, ByteArray.size_append, fpCoordBytes_size, h1, h2, h3, h4]

/-- **The model reads back the point of the second group it wrote.** Each window of 64 bytes is one
    of the four coordinates. -/
theorem g2Of_pointBytes {P : AffinePt (ℕ × ℕ)} (h : Canon₂ P) :
    g2Of? (g2PointBytes P) = some P := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have s1 := fpCoordBytes_size h1
  have s2 := fpCoordBytes_size h2
  have s3 := fpCoordBytes_size h3
  have s4 := fpCoordBytes_size h4
  set a := fpCoordBytes P.1.1 with ha
  set b := fpCoordBytes P.1.2 with hb
  set c := fpCoordBytes P.2.1 with hc
  set d := fpCoordBytes P.2.2 with hd
  have w1 := bytesSlice_mid ByteArray.empty a (b ++ (c ++ d)) 0 64 rfl s1.symm
  have w2 := bytesSlice_mid a b (c ++ d) 64 64 s1.symm s2.symm
  have w3 := bytesSlice_mid (a ++ b) c d 128 64 (by rw [ByteArray.size_append, s1, s2]) s3.symm
  have w4 := bytesSlice_mid (a ++ (b ++ c)) d ByteArray.empty 192 64
    (by simp only [ByteArray.size_append, s1, s2, s3]) s4.symm
  simp only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.append_assoc] at w1 w3 w4
  rw [g2PointBytes_eq, ← ha, ← hb, ← hc, ← hd, g2Of?, w1, w2, w3, w4, ha, hb, hc, hd,
    fpCoordOf_bytes _ h1, fpCoordOf_bytes _ h2, fpCoordOf_bytes _ h3, fpCoordOf_bytes _ h4]

/-- **256 bytes that are read as `P` are the bytes of `P`**, and `P` is canonical. The string is its
    four windows of 64 bytes, and each is one coordinate. -/
theorem g2PointBytes_of_read {b : Bytes} {P : AffinePt (ℕ × ℕ)} (hs : b.size = 256)
    (h : g2Of? b = some P) : Canon₂ P ∧ g2PointBytes P = b := by
  unfold g2Of? at h
  split at h
  · rename_i x y z w hx hy hz hw
    cases h
    obtain ⟨x1, x2⟩ := coordBytes_of_read (slice_size b 0 64 (by omega)) hx
    obtain ⟨y1, y2⟩ := coordBytes_of_read (slice_size b 64 64 (by omega)) hy
    obtain ⟨z1, z2⟩ := coordBytes_of_read (slice_size b 128 64 (by omega)) hz
    obtain ⟨w1, w2⟩ := coordBytes_of_read (slice_size b 192 64 (by omega)) hw
    refine ⟨⟨⟨x1, y1⟩, z1, w1⟩, ?_⟩
    rw [g2PointBytes_eq]
    dsimp only
    rw [x2, y2, z2, w2, slice_append_slice b 128 64 64 (by omega),
      slice_append_slice b 64 64 _ (by omega), slice_append_slice b 0 64 _ (by omega),
      slice_whole b _ hs]
  · cases h

/-- **The generator's negation, on the bytes of a canonical point**: the same `x`, and each
    coefficient of `y` replaced by its negative. It reads the point back and writes the result. -/
theorem g2NegEip_pointBytes {P : AffinePt (ℕ × ℕ)} (h : Canon₂ P) :
    Spec.g2NegEip (g2PointBytes P) =
      g2PointBytes (P.1, ((blsP - P.2.1) % blsP, (blsP - P.2.2) % blsP)) := by
  rw [Spec.g2NegEip, g2Of_pointBytes h]

end Midfall.Witness
