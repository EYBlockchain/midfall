import Midfall.Compiler.Coverage.VkAdvertised

/-! Round-trip the generator’s split 48-byte limbs into 64-byte EIP coordinates. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace Payload

open Vk

variable {n i j k : Nat} {a b : Bytes} {u v : G₁z} {s : G2fold} {xs : List Word256}


theorem roundtrip (h : a.size = 32) : wordToBytesBE (bytesToWordBE a) = a := by
  have hb := bytesToNatBE_lt_pow a
  rw [h] at hb
  change bytesToNatBE a < 2 ^ 256 at hb
  rw [wordToBytesBE,bytesToWordBE_eq_bytesToNatBE,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hb,
    natToBytesBE_bytesToNatBE_of_size h]

theorem encode_length (bs : List Nat) : (bytesFromNats bs).size = bs.length := by
  simp [bytesFromNats,ByteArray.size]

theorem pack (as bs : List Nat) :
    bytesFromNats (as ++ bs) = bytesFromNats as ++ bytesFromNats bs := by
  apply ByteArray.ext
  simp [bytesFromNats]

theorem reverse48 (n : Nat) : bytesFromNats (le48 n).reverse = bytesNatBE n 48 := by
  rw [bytesNatBE_eq_natToBytesBE]
  apply ByteArray.ext
  have he : Nat.toUInt8 ∘ UInt8.toNat = id := by funext x; exact UInt8.ofNat_toNat
  simp [bytesFromNats,le48,bytesToNats,natToBytesBE,natToBytesLE,List.map_map,he]

theorem app (a b : Bytes) : a ++ b = bytesAppend a b :=
  ByteArray.ext ByteArray.data_append

theorem pad : bytesFromNats (List.replicate 16 0) = eipPad := by decide +kernel

theorem halves (n : Nat) :
    wordToBytesBE (limbPair n).1 ++ wordToBytesBE (limbPair n).2 = fpCoordBytes n := by
  let ys := (le48 n).reverse
  have hy : ys.length = 48 := by simp [ys,le48_size]
  have ha : (bytesFromNats (List.replicate 16 0 ++ ys.take 16)).size = 32 := by
    simp [encode_length,hy]
  have hb : (bytesFromNats (ys.drop 16)).size = 32 := by simp [encode_length,hy]
  change wordToBytesBE (bytesToWordBE (bytesFromNats (List.replicate 16 0 ++ ys.take 16))) ++
    wordToBytesBE (bytesToWordBE (bytesFromNats (ys.drop 16))) = _
  rw [roundtrip ha,roundtrip hb,← pack,List.append_assoc,List.take_append_drop,pack]
  rw [show bytesFromNats ys = bytesNatBE n 48 from reverse48 n,pad,app]
  rfl

theorem zero : LoweringV3.g1WordsBytes ⟨0,0,0,0⟩ = g1PointBytes (0,0) := by
  decide +kernel

theorem point (u : G₁z) : LoweringV3.g1WordsBytes (encodeG1 u) = g1CodecC.toEip u := by
  change _ = g1PointBytes (g1zPair u)
  unfold encodeG1
  generalize g1zPair u = x at *
  rcases x with ⟨i,j⟩
  simp only [LoweringV3.g1WordsBytes]
  split
  · rename_i ht
    obtain ⟨hi,hj⟩ := Bool.and_eq_true_iff.mp ht
    rw [eq_of_beq hi,eq_of_beq hj]
    exact zero
  · change (wordToBytesBE (limbPair i).1 ++ wordToBytesBE (limbPair i).2) ++
      wordToBytesBE (limbPair j).1 ++ wordToBytesBE (limbPair j).2 = _
    rw [halves,ByteArray.append_assoc,halves,app]
    rfl

end Payload


#assert_axioms Payload.roundtrip [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.encode_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.pack [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.reverse48 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.halves [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.point [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
