import Midfall.Compiler.Coverage.VkTable

/-! The VK packer writes a byte-exact big-endian image of every program, including a final partial word. The only trailing bytes are zeros. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkPackG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkPackG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


private theorem pack_head (xs : List UInt8) (h : xs.length = 32) :
    bytesToNats (wordToBytesBE
      (((xs.map UInt8.toNat) >>= fun a => pure (a : Word256)).foldl
        (fun acc w => acc * 256 + w) 0)) = xs.map UInt8.toNat := by
  let bs := ByteArray.mk xs.toArray
  have hs : bs.size = 32 := by simp [bs,ByteArray.size,h]
  have hb : bytesToNatBE bs < 2^256 := by
    simpa only [hs,Midfall.pow_256_32] using Lowering.bytesToNatBE_lt_pow bs
  have he : wordToBytesBE (BitVec.ofNat 256 (bytesToNatBE bs)) = bs := by
    rw [wordToBytesBE,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hb,
      Lowering.natToBytesBE_bytesToNatBE_of_size hs]
  have hf : (((xs.map UInt8.toNat) >>= fun a => pure (a : Word256)).foldl
      (fun acc w => acc * 256 + w) (0 : Word256)) = BitVec.ofNat 256 (bytesToNatBE bs) := by
    rw [bind_pure_comp (fun a : Nat => (a : Word256))]
    change ((xs.map UInt8.toNat).map (fun a : Nat => (a : Word256))).foldl _ _ = _
    rw [List.foldl_map,List.foldl_map,bytesToNatBE,List.foldl_toArray]
    exact List.foldl_hom (BitVec.ofNat 256) (l := xs) (init := 0)
      (g₁ := fun x y => x * 256 + y.toNat) (g₂ := fun x y => x * 256 + (y.toNat : Word256))
      (fun x y => by rw [BitVec.ofNat_add,BitVec.ofNat_mul]; rfl)
  rw [hf,he]
  simp [bs,bytesToNats]

theorem packed_words (n : Nat) (xs : List UInt8) (h : xs.length = 32*n) :
    Vm.tableBytes (packedPackWords (xs.map UInt8.toNat) n) = xs.map UInt8.toNat := by
  induction n generalizing xs with
  | zero =>
    have hn : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    rfl
  | succ n ih =>
    have ht : (xs.take 32).length = 32 := by rw [List.length_take]; omega
    have hd : (xs.drop 32).length = 32*n := by rw [List.length_drop]; omega
    rw [packedPackWords,Vm.tableBytes,List.flatMap_cons]
    rw [show Generator.wordBytes = 32 from rfl,← List.map_take,← List.map_drop,
      pack_head _ ht]
    change _ ++ Vm.tableBytes _ = _
    rw [ih _ hd,← List.map_append,List.take_append_drop]

theorem packed_bytes (b : Bytes) :
    Vm.tableBytes (PackedProgramCodec.encodeWords b) =
      bytesToNats b ++ List.replicate (32 * PackedProgramCodec.wordLenForBytes b.size - b.size) 0 := by
  let n := PackedProgramCodec.wordLenForBytes b.size
  have h : b.size ≤ 32 * n := wordLenForBytes_le_mul b.size
  let xs := b.data.toList ++ List.replicate (32*n-b.size) (0 : UInt8)
  have hx : xs.length = 32*n := by simp [xs,Nat.add_sub_of_le h]
  have he := packed_words n xs hx
  simp only [xs,List.map_append,List.map_replicate] at he
  simp only [PackedProgramCodec.encodeWords,Generator.bytesToList,List.length_map,
    Array.length_toList,ByteArray.size_data,show Generator.wordBytes = 32 from rfl,
    Nat.mul_comm (PackedProgramCodec.wordLenForBytes b.size)]
  exact he

theorem unpack (b : Bytes) :
    PackedProgramCodec.decodeWords (PackedProgramCodec.encodeWords b) b.size = .ok b := by
  have h := wordLenForBytes_le_mul b.size
  have hc : ¬ b.size > (PackedProgramCodec.encodeWords b).length * Generator.wordBytes := by
    rw [packed_length,Nat.mul_comm]
    exact Nat.not_lt_of_ge h
  rw [PackedProgramCodec.decodeWords,ite_eq_right hc]
  dsimp only
  change (if ((Vm.tableBytes _).drop b.size).any _ then _ else
    (Except.ok (ByteArray.mk (((Vm.tableBytes _).take b.size).map Nat.toUInt8).toArray) : Except String Bytes)) = _
  have hl : (bytesToNats b).length = b.size := by simp [bytesToNats]
  rw [packed_bytes,List.drop_left' hl,List.take_left' hl]
  simp [bytesToNats,Function.comp_def]


end Vk

#assert_axioms Vk.packed_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.packed_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.unpack [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

