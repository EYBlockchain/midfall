import Midfall.Proofs.Algebra.Stages.Opening.CallsPoint
import Midfall.Reference.Exec.Kzg.GSMul

/-!
# Midfall.Proofs.Algebra.Stages.Opening.CallsMsm: a multiplication of several pairs

## Purpose
The precompile `G1MSM` on a frame of `k ≥ 1` pairs of a typed point and a scalar answers with the
encoding of the sum of the products. The assumption `Eip2537.Holds` says this for one pair; the
model computes the sum with its own addition, so the fact for more pairs is proved here and is not a
new assumption. Layer: algebra (SPEC §10), part 1.

## Main definitions
None.

## Main statements
* `frame_cons`: a frame of pairs is its first pair, then the frame of the others.
* `g1MsmPairs_frame`: **the model reads the pairs back from the frame.**
* `coordsOf_gsmul`: the model's multiplication is the scalar action.
* `g1MsmOutput_pairs`: **a multiplication of `k ≥ 1` pairs is the sum of the products.**

## Proof strategy
`g1MsmPairs_frame`: induction on the pairs, for any bytes before the frame; the reader takes 128 and
32 bytes at a time (`bytesTake_mid`). `coordsOf_gsmul`: the clause `g1Msm1`, read through
`g1MsmPairs_frame`; the two encodings agree, so the coordinates agree. `g1MsmOutput_pairs`: the
running sum of the model is the pair of coordinates of the typed partial product (`coordsOf_mul`).

## Assumptions
`Eip2537.Holds` and `G1CodecLaws`, as hypotheses.

## Not covered
The empty frame: there the precompile fails (`g1MsmPairs?`), as EIP-2537 asks.

## References
`Midfall/Spec/Externals.lean` (`g1MsmOutput`); EIP-2537, "ABI for G1 MSM".
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Yul
open Midfall.Lowering (natToBytesBE_size)

/-! ### The frame -/

/-- A fold that appends is the start, then the fold from the empty string. -/
theorem foldl_append_pairs (l : List (Bytes × Bytes)) (a : Bytes) :
    l.foldl (fun acc pr => bytesAppend acc (bytesAppend pr.1 pr.2)) a =
      a ++ l.foldl (fun acc pr => bytesAppend acc (bytesAppend pr.1 pr.2)) Bytes.empty := by
  induction l generalizing a with
  | nil => exact (ByteArray.append_empty (b := a)).symm
  | cons q l ih =>
      rw [List.foldl_cons, List.foldl_cons, ih, ih (bytesAppend Bytes.empty _)]
      simp only [bytesAppend_eq_append]
      rw [show Bytes.empty = ByteArray.empty from rfl, ByteArray.empty_append,
        ByteArray.append_assoc]

/-- **A frame of pairs is its first pair, then the frame of the others.** The multiplication's frame
    and the pairing's (`pairingFrame`) have the same definition. -/
theorem frame_cons (q : Bytes × Bytes) (l : List (Bytes × Bytes)) :
    g1MsmFrame (q :: l) = q.1 ++ (q.2 ++ g1MsmFrame l) := by
  refine (foldl_append_pairs l (bytesAppend Bytes.empty (bytesAppend q.1 q.2))).trans ?_
  have h : bytesAppend Bytes.empty (bytesAppend q.1 q.2) = q.1 ++ q.2 := by
    rw [bytesAppend_eq_append, bytesAppend_eq_append]
    exact ByteArray.empty_append
  rw [h, ByteArray.append_assoc]
  rfl

section Pairs
variable {G : Type} [Group G] {g1 : G1Codec G}

/-- The size of a frame of typed pairs. -/
theorem msmFrame_size (hc : G1CodecLaws g1) (ps : List (G × Fr r)) :
    (g1MsmFrame (ps.map fun q => (g1.toEip q.1, frToInputBE q.2))).size =
      ps.length * g1MsmPairBytes := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
      rw [List.map_cons, frame_cons, ByteArray.size_append, ByteArray.size_append, ih,
        hc.eipWidth, frToInputBE, natToBytesBE_size, List.length_cons]
      show 128 + (32 + _) = (_ + 1) * 160
      change 128 + (32 + ps.length * 160) = _
      omega

/-- The reader's loop on a frame of typed pairs, after any bytes `A`. -/
theorem msmPairs_go (hc : G1CodecLaws g1) : ∀ (ps : List (G × Fr r)) (A : Bytes) (o : ℕ)
    (acc : List ((ℕ × ℕ) × ℕ)), o = A.size →
    g1MsmPairs?.go (A ++ g1MsmFrame (ps.map fun q => (g1.toEip q.1, frToInputBE q.2))) o
      ps.length acc = some (acc.reverse ++ ps.map fun q => (coordsOf g1 q.1, q.2.val))
  | [], A, o, acc, _ => by simp [g1MsmPairs?.go]
  | q :: ps, A, o, acc, ho => by
      have hs : (frToInputBE q.2).size = 32 := natToBytesBE_size _ _
      have hv : bytesToNatBE (frToInputBE q.2) = q.2.val := by
        rw [frToInputBE, bytesToNatBE_natToBytesBE]
        exact Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt q.2) (by decide))
      set F := g1MsmFrame (ps.map fun q => (g1.toEip q.1, frToInputBE q.2)) with hF
      have h1 := bytesTake_mid A (g1.toEip q.1) (frToInputBE q.2 ++ F) o g1Bytes ho
        (hc.eipWidth q.1).symm
      have hA : (A ++ g1.toEip q.1).size = o + g1Bytes := by
        rw [ByteArray.size_append, hc.eipWidth, ho]; rfl
      have h2 := bytesTake_mid (A ++ g1.toEip q.1) (frToInputBE q.2) F (o + g1Bytes) frBytes
        hA.symm hs.symm
      rw [ByteArray.append_assoc] at h2
      have hB : (A ++ g1.toEip q.1 ++ frToInputBE q.2).size = o + g1MsmPairBytes := by
        rw [ByteArray.size_append, hA, hs]; rfl
      have ih := msmPairs_go hc ps (A ++ g1.toEip q.1 ++ frToInputBE q.2) (o + g1MsmPairBytes)
        ((coordsOf g1 q.1, q.2.val) :: acc) hB.symm
      rw [← hF, ByteArray.append_assoc, ByteArray.append_assoc] at ih
      rw [List.map_cons, frame_cons, ← hF, List.length_cons, g1MsmPairs?.go]
      dsimp only
      rw [h1, h2]
      dsimp only
      rw [(coordsOf_spec hc q.1).2.2]
      dsimp only
      rw [hv, ih]
      simp

/-- **The model reads the pairs back from the frame**: the coordinates of each point and the
    canonical number of each scalar. Hypothesis: there is a pair. -/
theorem g1MsmPairs_frame (hc : G1CodecLaws g1) (ps : List (G × Fr r)) (hne : ps ≠ []) :
    g1MsmPairs? (g1MsmFrame (ps.map fun q => (g1.toEip q.1, frToInputBE q.2))) =
      some (ps.map fun q => (coordsOf g1 q.1, q.2.val)) := by
  have hl : 0 < ps.length := List.length_pos_iff.mpr hne
  have hp : g1MsmPairBytes = 160 := rfl
  have h := msmPairs_go hc ps Bytes.empty 0 [] rfl
  rw [show Bytes.empty = ByteArray.empty from rfl, ByteArray.empty_append] at h
  rw [g1MsmPairs?, msmFrame_size hc, Nat.mul_div_cancel _ (by omega : 0 < g1MsmPairBytes),
    ite_eq_right, h]
  · rfl
  · rw [Nat.mul_mod_left]
    simp only [bne_self_eq_false, Bool.or_false, beq_iff_eq, Nat.mul_eq_zero]
    omega

end Pairs

/-! ### The sum -/

section Sum
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {product : PairingProduct}

/-- The model accepts every pair of a typed frame. -/
theorem msmPairs_valid (h : Eip2537.Holds g1 c₂ product) (ps : List (G₁ × Fr r)) :
    (ps.map fun q => (coordsOf g1 q.1, q.2.val)).all (fun pr => g1PointMsmValid pr.1) = true := by
  rw [List.all_map, List.all_eq_true]
  exact fun q _ => coordsOf_valid h q.1

/-- The model's sum from the point at infinity on: the first summand is unchanged. -/
theorem affineAdd_zero (P : ℕ × ℕ) : affineAdd fpOps (0, 0) P = P := by
  rw [affineAdd, ite_eq_left (by decide)]

/-- **The model's multiplication is the scalar action**, from the clause `g1Msm1`. -/
theorem coordsOf_gsmul (h : Eip2537.Holds g1 c₂ product) (hc : G1CodecLaws g1) (s : Fr r)
    (Q : G₁) : affineSmul fpOps s.val (coordsOf g1 Q) = coordsOf g1 (gsmul s Q) := by
  have ha := h.g1Msm1 Q s
  have hp := g1MsmPairs_frame hc [(Q, s)] (by simp)
  have hv := msmPairs_valid h [(Q, s)]
  simp only [List.map_cons, List.map_nil] at hp hv
  obtain ⟨bS, eS, -⟩ := coordsOf_spec hc (gsmul s Q)
  rw [g1MsmOutput, hp] at ha
  dsimp only at ha
  rw [ite_eq_left hv, List.foldl_cons, List.foldl_nil, affineAdd_zero, Option.some.injEq, eS] at ha
  exact g1PointBytes_inj (below_affineSmul _ (coordsOf_spec hc Q).1) bS ha

/-- **A multiplication of `k ≥ 1` pairs is the sum of the products.**

    Reading: on the frame of the pairs `(Q, s)`, points in the 128-byte form and scalars as
    canonical words, the model of `G1MSM` answers with the encoding of `Σ s·Q`.

    Not said: anything for the empty list; there the precompile fails.

    Used by `msm_answer` (CallsWords.lean). -/
theorem g1MsmOutput_pairs (h : Eip2537.Holds g1 c₂ product) (hc : G1CodecLaws g1)
    (ps : List (G₁ × Fr r)) (hne : ps ≠ []) :
    Midfall.Yul.g1MsmOutput
        (Midfall.Yul.g1MsmFrame (ps.map fun q => (g1.toEip q.1, frToInputBE q.2))) =
      some (g1.toEip (ps.map fun q => gsmul q.2 q.1).prod) := by
  -- The running sum of the model is the pair of coordinates of the typed partial product.
  have hf : ∀ (l : List (G₁ × Fr r)) (A : G₁),
      (l.map fun q => (coordsOf g1 q.1, q.2.val)).foldl
        (fun (acc : ℕ × ℕ) (pr : (ℕ × ℕ) × ℕ) =>
          affineAdd fpOps acc (affineSmul fpOps pr.2 pr.1)) (coordsOf g1 A) =
        coordsOf g1 (A * (l.map fun q => gsmul q.2 q.1).prod) := by
    intro l
    induction l with
    | nil => intro A; simp
    | cons q l ih =>
        intro A
        rw [List.map_cons, List.foldl_cons, coordsOf_gsmul h hc, coordsOf_mul h hc, ih,
          List.map_cons, List.prod_cons, mul_assoc]
  have h1 := hf ps 1
  rw [coordsOf_one hc, one_mul] at h1
  rw [g1MsmOutput, g1MsmPairs_frame hc ps hne]
  dsimp only
  rw [ite_eq_left (msmPairs_valid h ps), h1, ← (coordsOf_spec hc _).2.1]

end Sum

end Midfall.Proofs.Algebra.Stages
