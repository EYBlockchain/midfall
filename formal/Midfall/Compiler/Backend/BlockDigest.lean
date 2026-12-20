import Midfall.Compiler.Backend.Digest

/-!
Read a padded Keccak input in consecutive 136-byte blocks, projecting
one eight-byte lane at a time. This avoids re-indexing the entire
input array for every byte during kernel reduction.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Digest

open VCVio.Algorithms.Keccak

private theorem byte (bs : ByteArray) (base lane i : Nat) :
    bs[base + (lane + i)]! = ((bs.data.toList.drop base).drop lane)[i]! := by
  simp only [getElem!_def,List.getElem?_drop,Array.getElem?_toList]
  rfl

def lane (xs : List UInt8) (v : UInt64) : UInt64 :=
  (List.range 8).foldl (fun w i =>
    let t := xs[i]!.toNat.toUInt64
    w ^^^ (t <<< (i * 8).toUInt64)) v

theorem update_eq (bs : ByteArray) (b j : Nat) (v : UInt64) :
    update bs b j v = lane ((bs.data.toList.drop (b * 136)).drop (j * 8)) v := by
  simp only [update,lane,byte]

def injectBlock (xs : List UInt8) (s : Lanes) : Lanes :=
  let u := fun j => lane (xs.drop (j * 8))
  ⟨u 0 s.l00, u 1 s.l10, u 2 s.l20, u 3 s.l30, u 4 s.l40,
   u 5 s.l01, u 6 s.l11, u 7 s.l21, u 8 s.l31, u 9 s.l41,
   u 10 s.l02, u 11 s.l12, u 12 s.l22, u 13 s.l32, u 14 s.l42,
   u 15 s.l03, u 16 s.l13, s.l23, s.l33, s.l43,
   s.l04, s.l14, s.l24, s.l34, s.l44⟩

theorem injectBlock_eq (bs : ByteArray) (b : Nat) (s : Lanes) :
    inject bs b s = injectBlock (bs.data.toList.drop (b * 136)) s := by
  simp only [inject,injectBlock,update_eq]

def absorbBlocks (xs : List UInt8) (is : List ℕ) (s : Lanes) :=
  is.foldl (fun t i => perm (injectBlock (xs.drop (i * 136)) t)) s

def blockHash (bs : ByteArray) :=
  let p := padded bs
  let t := absorbBlocks p.data.toList (List.range (p.size / 136)) start
  Midfall.bytesToWordBE (squeeze (unpack t) 32)

theorem blockHash_eq (bs : ByteArray) : Midfall.keccak256 bs = blockHash bs := by
  rw [hash_eq]
  simp only [hash,digest,absorbFrom,blockHash,absorbBlocks,injectBlock_eq]

#assert_axioms blockHash_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Digest
