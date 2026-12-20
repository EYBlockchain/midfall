import Midfall.Compiler.CarriedExample.Input
import Midfall.Compiler.Backend.Vectors
import Midfall.Compiler.Backend.BlockDigest

/-! Kernel checked reductions for the two transcripts. Each entry has a
proof of its actual Keccak digest. A cache miss uses Keccak unchanged. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.CarriedExample

open Midfall Midfall.Halo2 Midfall.Yul

namespace TranscriptCache

open Backend.Digest

private def zeros (n : ℕ) : Bytes := ByteArray.mk (Array.replicate n 0)

private def first (v : Bool) : Bytes :=
  wordToBytesBE 7 ++ zeros 128 ++ wordToBytesBE 12 ++
  (instances v).foldl (fun out x => out ++ frToInputBE x) Bytes.empty ++ zeros 128

namespace good

private def theta : Entry :=
  ⟨first true,
   0x668bd4f4de1c10955b2eb54486ec6abb02e27c193930e680413c280a4e261cf6,
   by rw [blockHash_eq]; decide +kernel⟩

private def beta : Entry :=
  ⟨wordToBytesBE theta.value,
   0x9ff0a4940232dc3568532c4099ae501a07d25bbc12e151705fd2396d32f553f2,
   by rw [blockHash_eq]; decide +kernel⟩

private def gamma : Entry :=
  ⟨wordToBytesBE beta.value,
   0x469962a5beb5768954abed2485ce3e9a77ee9fba5b3a9f8a9df1c3d419efcdb6,
   by rw [blockHash_eq]; decide +kernel⟩

private def trash : Entry :=
  ⟨wordToBytesBE gamma.value,
   0x6da49587b9b0e07ce8dd8d7d74c2e8f03ecbda3c546eb0c67e6c24381031ead4,
   by rw [blockHash_eq]; decide +kernel⟩

private def y : Entry :=
  ⟨wordToBytesBE trash.value,
   0x362d5b2075032399d00b3dcbe9da463549be0d38f86fa1d449b641eedaba91b9,
   by rw [blockHash_eq]; decide +kernel⟩

private def x : Entry :=
  ⟨wordToBytesBE y.value ++ zeros 256,
   0xe80454c18feab03d83d7675f0d512baf1d4c4764f0913e6a02fe94ea6c5ced0b,
   by rw [blockHash_eq]; decide +kernel⟩

private def x1 : Entry :=
  ⟨wordToBytesBE x.value ++ zeros 96,
   0x9dfd64dc73bfbd6ef41674bde6144175e1a0e365b382ca0e6d2a0448826a027f,
   by rw [blockHash_eq]; decide +kernel⟩

private def x2 : Entry :=
  ⟨wordToBytesBE x1.value,
   0xdc6a1df871d8ff6199cccbe78e8f71cf0e1497f3c7aa6b78f3435dc6fcf3f620,
   by rw [blockHash_eq]; decide +kernel⟩

private def x3 : Entry :=
  ⟨wordToBytesBE x2.value ++ zeros 128,
   0x2c60e70305d006fcea3df27605ad80b5819a52d5a7eb732f0770b805df82be4c,
   by rw [blockHash_eq]; decide +kernel⟩

private def x4 : Entry :=
  ⟨wordToBytesBE x3.value ++ zeros 64,
   0xfca71f2ad3fad09d0ae9380c9b85fef0b76cef5085620e9fe188b0f9ffb235dc,
   by rw [blockHash_eq]; decide +kernel⟩

def entries := [theta, beta, gamma, trash, y, x, x1, x2, x3, x4]

end good

namespace bad

private def theta : Entry :=
  ⟨first false,
   0x37fafcc9601fe932d1b092202b1ba3d0aa2ddb9c56e41cda0271673933aedca6,
   by rw [blockHash_eq]; decide +kernel⟩

private def beta : Entry :=
  ⟨wordToBytesBE theta.value,
   0x1bd13da697278715bd782b178cb996851d92e432fb2cb442778bed86b66cab,
   by rw [blockHash_eq]; decide +kernel⟩

private def gamma : Entry :=
  ⟨wordToBytesBE beta.value,
   0xa9093c567be247c4e3dfa74028644e2beea98a74ba86335f628786c1d0575bbb,
   by rw [blockHash_eq]; decide +kernel⟩

private def trash : Entry :=
  ⟨wordToBytesBE gamma.value,
   0x68b55cf67b8a1b33a139328e3e2da58d0148b29b7115ee3e2b722a99dcdc4422,
   by rw [blockHash_eq]; decide +kernel⟩

private def y : Entry :=
  ⟨wordToBytesBE trash.value,
   0x4d7594e6d27e41fd6eb72a9f43c39e940ea69df83f1a5d3241abcf2fb6d72440,
   by rw [blockHash_eq]; decide +kernel⟩

private def x : Entry :=
  ⟨wordToBytesBE y.value ++ zeros 256,
   0xbcce74374db22dda529e86dd7da496c0ceafc87f2006c927d94397bc2580c600,
   by rw [blockHash_eq]; decide +kernel⟩

private def x1 : Entry :=
  ⟨wordToBytesBE x.value ++ zeros 96,
   0x2ca81a29ebf5b275cc7f330869cb20b191f17875900a78470e9c19147d2976f7,
   by rw [blockHash_eq]; decide +kernel⟩

private def x2 : Entry :=
  ⟨wordToBytesBE x1.value,
   0x587a51838f3b1f4c2ce1721f4bab4d043e0163a1635d98476e061712f8e1c130,
   by rw [blockHash_eq]; decide +kernel⟩

private def x3 : Entry :=
  ⟨wordToBytesBE x2.value ++ zeros 128,
   0x9e17931fd32987baf1e6f348b2d54cdbb5d64c2058c02c21e0d4b8c0206a0b85,
   by rw [blockHash_eq]; decide +kernel⟩

private def x4 : Entry :=
  ⟨wordToBytesBE x3.value ++ zeros 64,
   0x552d6f023b20254c2133693a98ef5640db0bd0eee59ec085d1dac6b5d326acf7,
   by rw [blockHash_eq]; decide +kernel⟩

def entries := [theta, beta, gamma, trash, y, x, x1, x2, x3, x4]

end bad

def frozen (v : Bool) := lookup (if v then good.entries else bad.entries)

theorem frozen_eq (v : Bool) : frozen v = keccak256 := lookup_eq _

#assert_axioms frozen_eq [propext, Classical.choice, Quot.sound] native []

end TranscriptCache

end Midfall.CheckedGenerator.CarriedExample

