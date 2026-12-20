import Midfall.Compiler.PointCheck.BatchMSM

/-!
The validation calls always multiply by zero. Every successful G1MSM
therefore returns the same encoding of the point at infinity, for both
the batch and the single-pair call.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.PointCheck.BatchMSM

open Midfall Midfall.Lowering Midfall.Assumptions
open Midfall.Yul (bytesNatBE g1MsmPairs? g1MsmValidInput g1MsmOutput g1PointBytes
  affineAdd affineSmul fpOps)

variable {points : List Bytes} {decoded : List ((Nat × Nat) × Nat)}

/-- In a successful parse every scalar is read at the end of its own
160-byte pair, regardless of the previous point encodings. -/
private theorem scan_zero (hs : ∀ p ∈ points, p.size = 128)
    (pre : Bytes) (acc : List ((Nat × Nat) × Nat)) (hz : ∀ a ∈ acc, a.2 = 0)
    (h : g1MsmPairs?.go (pre ++ frame points) pre.size points.length acc = some decoded) :
    ∀ a ∈ decoded, a.2 = 0 := by
  induction points generalizing pre acc with
  | nil =>
    rw [List.length_nil, g1MsmPairs?.go, Option.some.injEq] at h
    simpa [← h] using hz
  | cons p ps ih =>
    rw [List.forall_mem_cons] at hs
    have right : bytesTake (pre ++ (pair p ++ frame ps)) (pre.size + Yul.g1Bytes)
        Yul.frBytes = some (bytesNatBE 0 32) := by
      rw [Lowering.bytesTake_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
        pair, append_eq, ByteArray.append_assoc,
        Lowering.bytesTake_append_right (by rw [hs.1]; decide), hs.1,
        show Yul.g1Bytes - 128 = 0 by rfl,
        Lowering.bytesTake_append_left (by rw [bytesNatBE_size]; decide)]
      exact bytesTake_whole_of_size (bytesNatBE_size ..)
    rw [List.length_cons, frame_cons, g1MsmPairs?.go, right] at h
    split at h
    · rename_i hscalar
      cases hscalar
      split at h
      · have advance : pre.size + Yul.g1MsmPairBytes = (pre ++ pair p).size := by
          rw [ByteArray.size_append, pair_size hs.1]
          rfl
        rw [← ByteArray.append_assoc, advance] at h
        apply ih hs.2 _ _ _ h
        rw [List.forall_mem_cons]
        exact ⟨by rw [bytesToNatBE_bytesNatBE, Nat.zero_mod], hz⟩
      · contradiction
    · contradiction

theorem scalars_zero (hs : ∀ p ∈ points, p.size = 128)
    (h : g1MsmPairs? (frame points) = some decoded) : ∀ a ∈ decoded, a.2 = 0 := by
  unfold g1MsmPairs? at h
  split at h
  · contradiction
  · rw [frame_size hs, show Yul.g1MsmPairBytes = 160 by rfl,
      Nat.mul_div_cancel_left _ (by decide : 0 < 160)] at h
    apply scan_zero hs ByteArray.empty [] (by simp)
    rwa [ByteArray.empty_append, ByteArray.size_empty]

private theorem sum_zero (hz : ∀ a ∈ decoded, a.2 = 0) :
    decoded.foldl (fun (acc : Nat × Nat) (pr : (Nat × Nat) × Nat) =>
      affineAdd fpOps acc (affineSmul fpOps pr.2 pr.1)) (0,0) = (0,0) := by
  induction decoded with
  | nil => rfl
  | cons a rest ih =>
    rw [List.forall_mem_cons] at hz
    rw [List.foldl_cons, hz.1]
    exact ih hz.2

theorem frame_output (hs : ∀ p ∈ points, p.size = 128)
    (hv : g1MsmValidInput (frame points) = true) :
    g1MsmOutput (frame points) = some (g1PointBytes (0,0)) := by
  unfold g1MsmValidInput at hv
  unfold g1MsmOutput
  cases h : g1MsmPairs? (frame points) with
  | none => rw [h] at hv; contradiction
  | some ps =>
    rw [h] at hv
    dsimp only at hv ⊢
    rw [ite_eq_left hv, sum_zero (scalars_zero hs h)]

theorem pair_output {p : Bytes} (hp : p.size = 128)
    (hv : g1MsmValidInput (pair p) = true) :
    g1MsmOutput (pair p) = some (g1PointBytes (0,0)) := by
  have he : frame [p] = pair p := by
    rw [frame_cons, show frame [] = ByteArray.empty by rfl, ByteArray.append_empty]
  rw [← he] at hv ⊢
  exact frame_output (by simpa using hp) hv

#assert_axioms frame_output [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair_output [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.PointCheck.BatchMSM
