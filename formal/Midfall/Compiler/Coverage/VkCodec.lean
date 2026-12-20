import Midfall.Compiler.Coverage.Setup

/-! The pinned affine point encoders always return their full four or
eight words. These lemmas apply to all group elements, including the
identity, and to all VK commitment vectors. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkCodecG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkCodecG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


def le48 (n : Nat) := bytesToNats (natToBytesLE n 48)

def limbPair (n : Nat) : Word256 × Word256 :=
  let b := (le48 n).reverse
  (bytesToWordBE (bytesFromNats (List.replicate 16 0 ++ b.take 16)),
   bytesToWordBE (bytesFromNats (b.drop 16)))

theorem le48_size (n : Nat) : (le48 n).length = 48 := by
  have h := natToBytesBE_size n 48
  unfold natToBytesBE at h
  change ((natToBytesLowFirst n 48).data.toList.reverse.toArray).size = 48 at h
  simpa only [le48,bytesToNats,natToBytesLE,List.length_map,List.length_reverse,
    Array.length_toList,List.size_toArray] using h

theorem fpLittle (n : Nat) (site : String) :
    fp48LeToBe (le48 n) site = .ok (le48 n).reverse := by
  rw [fp48LeToBe,le48_size]
  rfl

theorem fpBig (n : Nat) : fp48BeToHiLo (le48 n).reverse = .ok (limbPair n) := by
  rw [fp48BeToHiLo,List.length_reverse,le48_size]
  rfl

def encodeG1 (a : G₁z) : G1Words :=
  let (x,y) := g1zPair a
  if x == 0 && y == 0 then ⟨0,0,0,0⟩ else
    ⟨(limbPair x).1,(limbPair x).2,(limbPair y).1,(limbPair y).2⟩

def words (g : G1Words) := [g.xHi,g.xLo,g.yHi,g.yLo]

def limbG2 (s : G2fold) (i : Nat) :=
  limbPair (bytesToNatBE ((g2foldToEip s).extract (i*64) ((i+1)*64)))

def encodeG2 (s : G2fold) : List Word256 :=
  if s == 1 then List.replicate 8 0 else
    [(limbG2 s 0).1,(limbG2 s 0).2,(limbG2 s 1).1,(limbG2 s 1).2,
     (limbG2 s 2).1,(limbG2 s 2).2,(limbG2 s 3).1,(limbG2 s 3).2]

theorem size_g2 (s : G2fold) : (encodeG2 s).length = 8 := by
  unfold encodeG2
  split <;> rfl

theorem g1 (a : G₁z) :
    g1ToU256s (Release.Pinned.codecs.g1Repr a) = .ok (words (encodeG1 a)) := by
  let x := (g1zPair a).1
  let y := (g1zPair a).2
  change g1ToU256s (if x == 0 && y == 0 then ⟨none,true⟩
    else ⟨some (le48 x,le48 y),false⟩) = .ok (words
      (if x == 0 && y == 0 then ⟨0,0,0,0⟩ else
        ⟨(limbPair x).1,(limbPair x).2,(limbPair y).1,(limbPair y).2⟩))
  split
  · rfl
  · simp only [g1ToU256s,fpLittle,fpBig,bind,Except.bind]
    rfl

theorem g2 (s : G2fold) :
    g2ToU256s (Release.Pinned.codecs.g2Repr s) = .ok (encodeG2 s) := by
  let n (i : Nat) := bytesToNatBE ((g2foldToEip s).extract (i*64) ((i+1)*64))
  change g2ToU256s (if s == 1 then ⟨none,true⟩ else
    ⟨some ((le48 (n 0),le48 (n 1)),(le48 (n 2),le48 (n 3))),false⟩) = _
  unfold encodeG2
  split
  · rfl
  · simp only [g2ToU256s,fpLittle,fpBig,bind,Except.bind]
    rfl

theorem commitments (xs : List G₁z) :
    (xs.mapM fun a => g1ToU256s (Release.Pinned.codecs.g1Repr a) >>= vkG1WordsOf) =
      .ok (xs.map encodeG1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,ih,g1]
    rfl

end Vk

#assert_axioms Vk.le48_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.fpLittle [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.fpBig [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.size_g2 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.g1 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.g2 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.commitments [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

