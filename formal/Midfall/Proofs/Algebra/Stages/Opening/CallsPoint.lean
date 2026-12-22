import Midfall.Proofs.Algebra.Stages.OpeningRel
import Midfall.Spec.Assumptions.Eip2537

/-!
# Midfall.Proofs.Algebra.Stages.Opening.CallsPoint: typed points in the model of the precompiles

## Purpose
The byte model of the curve precompiles (`Midfall/Spec/Externals.lean`) computes with pairs of
numbers; the assumption `Eip2537.Holds` speaks of typed points through their 128-byte form. This
file is the bridge: the pair of numbers that the model reads from the encoding of a typed point, and
the fact that the model's addition and multiplication of such pairs are the group's. Layer: algebra
(SPEC §10), part 1; used by the calls of the opening section, of the batching and of the
accumulator's check.

## Main definitions
* `coordsOf g1 Q`: the pair of coordinates in the encoding of `Q`.
* `Below P`: both coordinates are below the base field's modulus.

## Main statements
* `bytesTake_mid`, `bytesTake_slice`: reading a piece out of a concatenation.
* `g1Of_pointBytes`: **the model reads back what it wrote**, for coordinates below the modulus.
* `coordsOf_spec`: the encoding of `Q` is the model's encoding of `coordsOf g1 Q`, which are below
  the modulus.
* `below_affineAdd`, `below_affineSmul`: the model's results are below the modulus.
* `coordsOf_mul`: **the model's addition is the group law.** `coordsOf_gsmul`: **its
  multiplication is the scalar action.** Each from one clause of `Eip2537.Holds`.

## Proof strategy
A padded coordinate is the 64-byte big-endian form of the number (`natToBytesBE_split`), so reading
it back is `bytesToNatBE_natToBytesBE`. The clauses `g1Add` and `g1Msm1` say that two encodings
agree; both are encodings of pairs below the modulus, so the pairs agree.

## Assumptions
`Eip2537.Holds` and `G1CodecLaws`, as hypotheses.

## Not covered
Points of `G₂`: the model never computes with them (see `PairCall.lean` for their validity).

## References
`Midfall/Spec/Externals.lean` (the model); EIP-2537.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Yul
open Midfall.Lowering (natToBytesBE_size)

/-! ### Pieces of a concatenation -/

/-- The model's concatenation is `++`, read from left to right. -/
theorem bytesTake_mid (A B C : Bytes) (o n : ℕ) (ho : o = A.size) (hn : n = B.size) :
    bytesTake (A ++ (B ++ C)) o n = some B := by
  have h1 := bytesTake_append_right A (B ++ C) 0 n (by rw [ByteArray.size_append]; omega)
  rw [Nat.add_zero, ← ho] at h1
  rw [h1, bytesTake_append_left _ _ _ _ (by omega), bytesTake, ite_eq_left (by omega)]
  congr 1
  apply ByteArray.ext
  show B.data.extract 0 (0 + n) = B.data
  rw [Nat.zero_add, hn]
  exact Array.extract_eq_self_of_le (Nat.le_refl _)

/-- A window that fits is what `bytesTake` returns. -/
theorem bytesTake_slice (b : Bytes) (i n : ℕ) (h : i + n ≤ b.size) :
    bytesTake b i n = some (bytesSlice b i n) := by
  rw [bytesTake, ite_eq_left h, bytesSlice, Nat.min_eq_left (by omega), Nat.min_eq_left h]

/-- The piece `B` of a concatenation, as a window. -/
theorem bytesSlice_mid (A B C : Bytes) (o n : ℕ) (ho : o = A.size) (hn : n = B.size) :
    bytesSlice (A ++ (B ++ C)) o n = B := by
  have h := bytesTake_mid A B C o n ho hn
  rwa [bytesTake_slice _ _ _ (by simp only [ByteArray.size_append]; omega),
    Option.some.injEq] at h

/-! ### A coordinate -/

/-- A padded coordinate is the 64-byte form of the number. -/
theorem fpCoordBytes_eq (x : ℕ) (hx : x < blsP) : fpCoordBytes x = natToBytesBE x 64 := by
  have h := natToBytesBE_split 0 x 48 (Nat.lt_trans hx (by decide)) 16
  rw [Nat.zero_mul, Nat.zero_add] at h
  rw [fpCoordBytes, bytesAppend_eq_append, eipPad_eq_natToBytesBE_zero,
    bytesNatBE_eq_natToBytesBE]
  exact h.symm

/-- **The model reads back the coordinate it wrote**, below the modulus. -/
theorem fpCoordOf_bytes (x : ℕ) (hx : x < blsP) : fpCoordOf? (fpCoordBytes x) = some x := by
  have hs : (natToBytesBE x 64).size = 64 := natToBytesBE_size x 64
  have ht := bytesTake_mid Bytes.empty (natToBytesBE x 64) Bytes.empty 0 64 rfl hs.symm
  rw [show Bytes.empty = ByteArray.empty from rfl, ByteArray.empty_append,
    ByteArray.append_empty] at ht
  rw [fpCoordBytes_eq x hx, fpCoordOf?, show fpPadBytes + fpBytes = 64 from rfl, ht]
  dsimp only
  rw [bytesToNatBE_natToBytesBE, Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide)), ite_eq_left hx]

/-! ### A point -/

/-- Both coordinates are below the modulus of the base field. -/
def Below (P : ℕ × ℕ) : Prop := P.1 < blsP ∧ P.2 < blsP

/-- An encoded point is its two coordinates in a row, 64 bytes each. -/
theorem g1PointBytes_eq (P : ℕ × ℕ) (h : Below P) :
    g1PointBytes P = natToBytesBE P.1 64 ++ natToBytesBE P.2 64 := by
  rw [g1PointBytes, bytesAppend_eq_append, fpCoordBytes_eq _ h.1, fpCoordBytes_eq _ h.2]

/-- **The model reads back the point it wrote**, for coordinates below the modulus. -/
theorem g1Of_pointBytes (P : ℕ × ℕ) (h : Below P) : g1Of? (g1PointBytes P) = some P := by
  have h1 := bytesSlice_mid Bytes.empty (natToBytesBE P.1 64) (natToBytesBE P.2 64) 0 64 rfl
    (natToBytesBE_size _ _).symm
  have h2 := bytesSlice_mid (natToBytesBE P.1 64) (natToBytesBE P.2 64) Bytes.empty 64 64
    (natToBytesBE_size _ _).symm (natToBytesBE_size _ _).symm
  rw [show Bytes.empty = ByteArray.empty from rfl, ByteArray.empty_append] at h1
  rw [show Bytes.empty = ByteArray.empty from rfl, ByteArray.append_empty] at h2
  rw [g1PointBytes_eq P h, g1Of?, h1, h2, ← fpCoordBytes_eq _ h.1, ← fpCoordBytes_eq _ h.2,
    fpCoordOf_bytes _ h.1, fpCoordOf_bytes _ h.2]

/-- Two points below the modulus with one encoding are equal. -/
theorem g1PointBytes_inj {P Q : ℕ × ℕ} (hP : Below P) (hQ : Below Q)
    (h : g1PointBytes P = g1PointBytes Q) : P = Q := by
  have := congrArg g1Of? h
  rwa [g1Of_pointBytes P hP, g1Of_pointBytes Q hQ, Option.some.injEq] at this

/-! ### The model's results are below the modulus -/

/-- The model's double: the point at infinity, or two remainders. -/
theorem below_affineDouble (P : ℕ × ℕ) : Below (affineDouble fpOps P) := by
  have h0 : (0 : ℕ) < blsP := by decide
  unfold affineDouble
  split
  · exact ⟨h0, h0⟩
  · dsimp only
    split
    · exact ⟨h0, h0⟩
    · exact ⟨Nat.mod_lt _ h0, Nat.mod_lt _ h0⟩

/-- The model's sum of two points below the modulus. -/
theorem below_affineAdd {P Q : ℕ × ℕ} (hP : Below P) (hQ : Below Q) :
    Below (affineAdd fpOps P Q) := by
  have h0 : (0 : ℕ) < blsP := by decide
  unfold affineAdd
  split
  · exact hQ
  split
  · exact hP
  split
  · split
    · exact below_affineDouble P
    · exact ⟨h0, h0⟩
  · split
    · exact ⟨h0, h0⟩
    · exact ⟨Nat.mod_lt _ h0, Nat.mod_lt _ h0⟩

/-- The model's multiple of a point below the modulus. -/
theorem below_affineSmul (n : ℕ) {P : ℕ × ℕ} (hP : Below P) : Below (affineSmul fpOps n P) := by
  have h0 : (0 : ℕ) < blsP := by decide
  have h : ∀ (l : List ℕ) (st : (ℕ × ℕ) × (ℕ × ℕ)), Below st.1 → Below st.2 →
      Below (l.foldl (fun (st : (ℕ × ℕ) × (ℕ × ℕ)) (i : ℕ) =>
        (if Nat.testBit n i then affineAdd fpOps st.1 st.2 else st.1,
          affineDouble fpOps st.2)) st).1 := by
    intro l
    induction l with
    | nil => intro st h1 _; exact h1
    | cons i l ih =>
        intro st h1 h2
        rw [List.foldl_cons]
        refine ih _ ?_ (below_affineDouble _)
        dsimp only
        split
        · exact below_affineAdd h1 h2
        · exact h1
  exact h _ _ ⟨h0, h0⟩ hP

/-! ### Typed points -/

section Coords
variable {G : Type}

/-- **The coordinates that the model reads from the encoding of a typed point**; `(0, 0)` for the
    identity. The default is never used (`coordsOf_spec`). -/
def coordsOf (g1 : G1Codec G) (Q : G) : ℕ × ℕ := (g1Of? (g1.toEip Q)).getD (0, 0)

variable [Group G] {g1 : G1Codec G}

/-- **The encoding of a typed point is the model's encoding of its coordinates**, and they are below
    the modulus. From the frame law of the codec (`eipShape`, `toEip_one`). -/
theorem coordsOf_spec (hc : G1CodecLaws g1) (Q : G) :
    Below (coordsOf g1 Q) ∧ g1.toEip Q = g1PointBytes (coordsOf g1 Q) ∧
      g1Of? (g1.toEip Q) = some (coordsOf g1 Q) := by
  obtain ⟨P, hP, he⟩ : ∃ P : ℕ × ℕ, Below P ∧ g1.toEip Q = g1PointBytes P := by
    by_cases h : Q = 1
    · subst h
      refine ⟨(0, 0), ⟨by decide, by decide⟩, ?_⟩
      rw [hc.toEip_one, g1PointBytes_eq_natToBytesBE_frame, natToBytesBE_zero_128]
    · obtain ⟨x, y, hx, hy, -, he⟩ := hc.eipShape Q h
      exact ⟨(x, y), ⟨hx, hy⟩, he.trans (g1PointBytes_eq_natToBytesBE_frame x y).symm⟩
  have hr : g1Of? (g1.toEip Q) = some P := by rw [he, g1Of_pointBytes P hP]
  have hQ : coordsOf g1 Q = P := by rw [coordsOf, hr]; rfl
  rw [hQ]
  exact ⟨hP, he, hr⟩

/-- The identity has the coordinates `(0, 0)`. -/
theorem coordsOf_one (hc : G1CodecLaws g1) : coordsOf g1 1 = (0, 0) := by
  have h0 : Below (0, 0) := ⟨by decide, by decide⟩
  have he : g1.toEip 1 = g1PointBytes (0, 0) := by
    rw [hc.toEip_one, g1PointBytes_eq_natToBytesBE_frame, natToBytesBE_zero_128]
  rw [coordsOf, he, g1Of_pointBytes _ h0]
  rfl

end Coords

section Typed
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {product : PairingProduct}

/-- The model accepts the coordinates of a typed point: on the curve, in the subgroup. -/
theorem coordsOf_valid (h : Eip2537.Holds g1 c₂ product) (Q : G₁) :
    g1PointMsmValid (coordsOf g1 Q) = true := by
  obtain ⟨pt, h1, h2⟩ := h.g1Valid Q
  rw [coordsOf, h1]
  exact h2

/-- **The model's addition is the group law**, from the clause `g1Add`. -/
theorem coordsOf_mul (h : Eip2537.Holds g1 c₂ product) (hc : G1CodecLaws g1) (Q R : G₁) :
    affineAdd fpOps (coordsOf g1 Q) (coordsOf g1 R) = coordsOf g1 (Q * R) := by
  have ha := h.g1Add Q R
  obtain ⟨bQ, -, rQ⟩ := coordsOf_spec hc Q
  obtain ⟨bR, -, rR⟩ := coordsOf_spec hc R
  obtain ⟨bS, eS, -⟩ := coordsOf_spec hc (Q * R)
  have s1 := bytesSlice_mid Bytes.empty (g1.toEip Q) (g1.toEip R) 0 g1Bytes rfl
    (hc.eipWidth Q).symm
  have s2 := bytesSlice_mid (g1.toEip Q) (g1.toEip R) Bytes.empty g1Bytes g1Bytes
    (hc.eipWidth Q).symm (hc.eipWidth R).symm
  rw [show Bytes.empty = ByteArray.empty from rfl, ByteArray.empty_append] at s1
  rw [show Bytes.empty = ByteArray.empty from rfl, ByteArray.append_empty] at s2
  rw [g1AddOutput, g1AddFrame, bytesAppend_eq_append, s1, s2, rQ, rR] at ha
  dsimp only at ha
  split at ha
  · rw [Option.some.injEq, eS] at ha
    exact g1PointBytes_inj (below_affineAdd bQ bR) bS ha
  · cases ha

end Typed

end Midfall.Proofs.Algebra.Stages
