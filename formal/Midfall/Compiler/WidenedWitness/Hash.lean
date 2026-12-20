import Midfall.Compiler.Backend.BlockDigest
import Midfall.Compiler.Backend.Vectors

/-! Checked Keccak cache entries for transcript, deployment and batch
preimages. A digest in a table is never trusted. Each entry proves the
hash of the exact named byte string supplied to its constructor. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.WidenedWitness.Hash

open Midfall Backend.Digest

def words (xs : List Word256) : Bytes :=
  ⟨(xs.flatMap fun w => (wordToBytesBE w).data.toList).toArray⟩

def entry (xs : List Word256) (h : H256) (proof : blockHash (words xs) = h) : Entry :=
  ⟨words xs, h, (blockHash_eq _).trans proof⟩

theorem at_words (xs : List Word256) (h : H256) (proof : blockHash (words xs) = h) :
    keccak256 (words xs) = h := (entry xs h proof).valid

#assert_axioms at_words [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.WidenedWitness.Hash

