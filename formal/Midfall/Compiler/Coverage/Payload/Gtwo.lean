import Midfall.Compiler.Coverage.Payload.Limbs

/-! Both G2 headers recover the exact public EIP-2537 frame, including at infinity. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace Payload

open Vk

variable {n i j k : Nat} {a b : Bytes} {u v : G₁z} {s : G2fold} {xs : List Word256}


def dump (xs : List Word256) : Bytes := xs.foldl (fun b x => b ++ wordToBytesBE x) Bytes.empty

theorem dump_initial (xs : List Word256) (a : Bytes) :
    xs.foldl (fun b x => b ++ wordToBytesBE x) a = a ++ dump xs := by
  suffices h : ∀ a b : Bytes, xs.foldl (fun b x => b ++ wordToBytesBE x) (a ++ b) =
      a ++ xs.foldl (fun b x => b ++ wordToBytesBE x) b by
    have h' := h a ByteArray.empty
    rw [ByteArray.append_empty] at h'
    exact h'
  intro x y
  induction xs generalizing y with
  | nil => rfl
  | cons n ns ih =>
    rw [List.foldl_cons,List.foldl_cons,ByteArray.append_assoc,ih]

theorem dump_append (xs ys : List Word256) : dump (xs ++ ys) = dump xs ++ dump ys := by
  rw [dump,List.foldl_append,dump_initial ys]
  rfl

theorem dump_words (p : G1Words) : dump (words p) = LoweringV3.g1WordsBytes p := by
  change ByteArray.empty ++ wordToBytesBE p.xHi ++ wordToBytesBE p.xLo ++ wordToBytesBE p.yHi ++
    wordToBytesBE p.yLo = _
  rw [ByteArray.empty_append]
  rfl

def coordinate (n : Nat) := [(limbPair n).1,(limbPair n).2]

theorem dump_coord (n : Nat) : dump (coordinate n) = fpCoordBytes n := by
  change ByteArray.empty ++ wordToBytesBE (limbPair n).1 ++ wordToBytesBE (limbPair n).2 = _
  rw [ByteArray.empty_append,halves]

theorem coord_at (hi : i < 4)
    (he : bytesSlice (g2foldToEip s) (i*64) 64 = fpCoordBytes n) (hn : n < blsP) :
    limbG2 s i = limbPair n := by
  rw [bytesSlice_at _ _ _ (by rw [g2foldToEip_size]; change _ ≤ 256; omega)] at he
  unfold limbG2
  rw [Nat.add_mul,one_mul,show (g2foldToEip s).extract (i*64) (i*64+64) = fpCoordBytes n from (ByteArray.ext ByteArray.data_extract).trans he,
    bytesToNatBE_fpCoordBytes _ hn]

theorem two_id : dump (List.replicate 8 0) = g2PointBytes ((0,0),(0,0)) := by
  decide +kernel

theorem two (s : G2fold) : dump (encodeG2 s) = g2foldToEip s := by
  unfold encodeG2
  split
  next h =>
    rw [eq_of_beq h,g2foldToEip,g2foldFrame_val]
    exact two_id
  next =>
    let p := (g2foldFrame s).1
    obtain ⟨ha,hb,hc,hd⟩ := g2foldFrame_canonical s
    rw [coord_at (s := s) (i := 0) (by decide) (bytesSlice_g2PointBytes_x0 p) ha,
        coord_at (s := s) (i := 1) (by decide) (bytesSlice_g2PointBytes_x1 p) hb,
        coord_at (s := s) (i := 2) (by decide) (bytesSlice_g2PointBytes_y0 p) hc,
        coord_at (s := s) (i := 3) (by decide) (bytesSlice_g2PointBytes_y1 p) hd]
    change dump (coordinate p.1.1 ++ coordinate p.1.2 ++ coordinate p.2.1 ++ coordinate p.2.2) =
      bytesAppend (bytesAppend (bytesAppend (bytesAppend ByteArray.empty (fpCoordBytes p.1.1))
        (fpCoordBytes p.1.2)) (fpCoordBytes p.2.1)) (fpCoordBytes p.2.2)
    simp only [dump_append,dump_coord,← app,ByteArray.empty_append]

end Payload


#assert_axioms Payload.dump_initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.dump_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.dump_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.dump_coord [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.coord_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.two_id [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.two [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
