import Midfall.Compiler.Backend.Digest

/-!
Ten exact Keccak digests on the sample transcript. Each stored answer
is kernel-checked on the bytes that select it. The lookup agrees with
the original hash on every byte string, including misses.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Digest

open Midfall

structure Entry where
  key : Bytes
  value : H256
  valid : keccak256 key = value

def lookup : List Entry → Bytes → H256
  | [], bs => keccak256 bs
  | e :: es, bs =>
    if bs.data.toList = e.key.data.toList then e.value else lookup es bs

theorem lookup_eq (es : List Entry) : lookup es = keccak256 := by
  funext bs
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [lookup]
    split
    · rename_i h
      exact e.valid.symm.trans (congrArg keccak256
        (ByteArray.ext (Array.toList_inj.mp h.symm)))
    · exact ih

private def zeros (n : ℕ) : Bytes := ByteArray.mk (Array.replicate n 0)

private def first := wordToBytesBE 7 ++ zeros 128 ++ wordToBytesBE 1 ++ zeros 160

private def theta : Entry :=
  ⟨first,
   0x7ae5db2746d73c90d70c3598522417dde2fea20dbe7211a432f0a7aabc999099,
   by rw [hash_eq]; decide +kernel⟩

private def beta : Entry :=
  ⟨wordToBytesBE theta.value,
   0xae18df94fcbb464d9f71e2a914df3b46d34d7f1110d6c9924edf61c2216943a4,
   by rw [hash_eq]; decide +kernel⟩

private def gamma : Entry :=
  ⟨wordToBytesBE beta.value,
   0xd135b0588f70cf3f9300a02e3a2e6f75fc864bd2d721a243c2e51c39cefe1f,
   by rw [hash_eq]; decide +kernel⟩

private def trash : Entry :=
  ⟨wordToBytesBE gamma.value,
   0xc709a5e44821935ddb5d287d91c4f92dac1a9a6cd5eceec9887d91df98258477,
   by rw [hash_eq]; decide +kernel⟩

private def y : Entry :=
  ⟨wordToBytesBE trash.value,
   0xfd6314d49a5efd4843df88c36f3fefbb27fb0150a973ab9d287d839b0f4468b1,
   by rw [hash_eq]; decide +kernel⟩

private def x : Entry :=
  ⟨wordToBytesBE y.value ++ zeros 256,
   0xd0ff23d16d147094442f83633d6ffc0bfd466e60aae5e2846aa34ca26882ac72,
   by rw [hash_eq]; decide +kernel⟩

private def x1 : Entry :=
  ⟨wordToBytesBE x.value ++ zeros 96,
   0x205fc8dadf00ee482c8aec9c22df18aba1ef4e23d204def9aadb9c8d269d0be5,
   by rw [hash_eq]; decide +kernel⟩

private def x2 : Entry :=
  ⟨wordToBytesBE x1.value,
   0x84eee7cd68ee45ca68cb302eb24b799b5efd381bfc42bb5afa445674613d41ee,
   by rw [hash_eq]; decide +kernel⟩

private def x3 : Entry :=
  ⟨wordToBytesBE x2.value ++ zeros 128,
   0xd6bc62d2847ddc42d792ae0f4801d6a317660c91ad78341977f8401ec2667317,
   by rw [hash_eq]; decide +kernel⟩

private def x4 : Entry :=
  ⟨wordToBytesBE x3.value ++ zeros 64,
   0xcf93af357cfb3650c1e8cb110cc53bb70597bb4a2e423580a5bc33f799b0ff43,
   by rw [hash_eq]; decide +kernel⟩

def frozen := lookup [theta, beta, gamma, trash, y, x, x1, x2, x3, x4]

theorem frozen_eq : frozen = keccak256 := lookup_eq _

#assert_axioms frozen_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Digest
