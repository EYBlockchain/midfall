import Midfall.Compiler.Ceremony.Input

/-! One public two-pair check supplies both membership and the exact
algebraic consistency test used by the generator. This result concerns
the public relation. It says nothing about the secrecy or provenance of
a ceremony. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Ceremony

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul Midfall.Instances
open Midfall.Generator (srsTauIsConsistent srsTauCommitment)
open Midfall.LoweringV2

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Input

private theorem frame_two (a b c d : Bytes) :
    pairingFrame [(a,b),(c,d)] = bytesAppend (bytesAppend (bytesAppend a b) c) d := by
  show bytesAppend (bytesAppend Bytes.empty (bytesAppend a b)) (bytesAppend c d) = _
  apply ByteArray.ext
  simp only [bytesAppend,Array.append_assoc,show Bytes.empty.data = #[] from rfl,Array.empty_append]

private theorem append_size (a b : Bytes) : (bytesAppend a b).size = a.size + b.size := by
  show (a.data ++ b.data).size = _
  simp

private theorem frame_windows {a b c d : Bytes}
    (ha : a.size = g1Bytes) (hb : b.size = g2Bytes)
    (hc : c.size = g1Bytes) (hd : d.size = g2Bytes) :
    (pairingFrame [(a,b),(c,d)]).size = 768 ∧
    bytesSlice (pairingFrame [(a,b),(c,d)]) (g1Bytes + g2Bytes + g1Bytes) g2Bytes = d := by
  rw [frame_two]
  constructor
  · rw [append_size,append_size,append_size,ha,hb,hc,hd]
    rfl
  · rw [bytesSlice_window_after _ _ (by rw [append_size,append_size,ha,hb,hc]) hd.ge,
      ← hd,bytesSlice_full]

theorem frame_size (q : Input) : q.frame.size = 768 :=
  (frame_windows (Backend.codec.eipWidth _) (g2foldToEip_size _)
    (Backend.codec.eipWidth _) (g2PointBytes_size q.point.raw)).1

private theorem last_point (q : Input) :
    bytesSlice q.frame (g1Bytes + g2Bytes + g1Bytes) g2Bytes = q.point.bytes :=
  (frame_windows (Backend.codec.eipWidth _) (g2foldToEip_size _)
    (Backend.codec.eipWidth _) (g2PointBytes_size q.point.raw)).2

private theorem product_membership {bs : Bytes} (h : Backend.product bs = true) :
    ∃ s : G2fold, g2foldToEip s = bytesSlice bs (g1Bytes + g2Bytes + g1Bytes) g2Bytes := by
  classical
  by_contra hbad
  have hd : g2foldOfEip? (bytesSlice bs (g1Bytes + g2Bytes + g1Bytes) g2Bytes) = none := by
    rw [g2foldOfEip?,dite_eq_right hbad]
  have no : frameDecode g1CodecC g2foldOfEip? bs = none := by
    unfold frameDecode
    rw [hd]
    split
    · rename_i hn
      cases hn
    · rfl
  unfold Backend.product pairingProductOf at h
  rw [no] at h
  exact Bool.false_ne_true h

variable {q : Input} {s : G2fold}

theorem membership (h : q.Attested) : ∃! s, q.Represents s := by
  obtain ⟨s,hs⟩ := product_membership h
  rw [last_point] at hs
  exact ⟨s,hs.symm,fun _ ht => unique ht hs.symm⟩

theorem attested_iff (hs : q.Represents s) :
    q.Attested ↔ srsTauIsConsistent (P := pairingC) q.basis q.key.domain.getOmega s = true := by
  unfold Attested frame
  dsimp only
  rw [show q.point.bytes = g2foldToEip s from hs]
  refine (Backend.holds.pairing2 _ _ _ _).trans ?_
  rw [show Additive.ofMul g1zGen⁻¹ = -Additive.ofMul g1zGen from rfl,
      map_neg,LinearMap.neg_apply,add_neg_eq_zero]
  unfold srsTauIsConsistent
  dsimp only
  rw [decideBool_eq_true_iff,Additive.toMul.injective.eq_iff]
  rfl

theorem attestation (h : q.Attested) :
    ∃! s, q.Represents s ∧
      srsTauIsConsistent (P := pairingC) q.basis q.key.domain.getOmega s = true := by
  obtain ⟨s,hs,hu⟩ := membership h
  exact ⟨s,⟨hs,(attested_iff hs).mp h⟩,fun _ ht => hu _ ht.1⟩

end Input

#assert_axioms Input.frame_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.membership [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.attested_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.attestation [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Ceremony

