import Midfall.Compiler.Coverage.SyntaxTwoLeafGoodDigests
import Midfall.Compiler.Coverage.SyntaxTwoLeafBadDigests
import Midfall.Compiler.Coverage.SyntaxTwoLeafCoordinates
import Midfall.Compiler.Coverage.SyntaxTwoLeafNative

/-! Bind both original native queries, the combined query, and every recorded intermediate word. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

/-- Recorded Rust outputs needed for the final native and EIP checks. -/
structure Reference where
  outer : Bytes
  carried : Bytes
  batched : Bytes
  preimage : Bytes
  hash : H256
  alpha : Nat
  points : List Bytes
  results : Bool × Bool × Bool

def frame (x y : Nat × Nat) :=
  pairingFrame [(g1PointBytes y,generatorBytes),(g1PointBytes x,negScaledBytes)]

def query (x y : G₁z) :=
  pairingFrame [(g1CodecC.toEip y,g2foldToEip (g2foldExp 1)),
    (g1CodecC.toEip x,g2foldToEip scaled⁻¹)]

theorem query_eq (x y : G₁z) : query x y = frame (g1zPair x) (g1zPair y) := by
  rw [query,exported_g2.1,exported_g2.2.2]
  rfl

def message (x y l q : Nat × Nat) :=
  wordToBytesBE accPairingBatchDomainTag ++ wordToBytesBE (frWord key.transcriptRepr) ++
  g1PointBytes y ++ g1PointBytes x ++ g1PointBytes q ++ g1PointBytes l

def capture (b : Bool) : Reference :=
  { outer := frame (outerLeft b) (outerRight b)
    carried := frame (carriedLeft b) (carriedRight b)
    batched := frame (batchedLeft b) (batchedRight b)
    preimage := message (outerLeft b) (outerRight b) (carriedLeft b) (carriedRight b)
    hash := BitVec.ofNat 256 (hashWord b)
    alpha := alphaWord b
    points := [outerLeft b,outerRight b,carriedLeft b,carriedRight b,
      batchedLeft b,batchedRight b].map WidenedWitness.compress
    results := (true,b,b) }

structure Recorded (b : Bool) (x : Reference) : Prop where
  outer : x.outer.data.toList = (capture b).outer.data.toList
  carried : x.carried.data.toList = (capture b).carried.data.toList
  batched : x.batched.data.toList = (capture b).batched.data.toList
  preimage : x.preimage.data.toList = (capture b).preimage.data.toList
  hash : x.hash = (capture b).hash
  alpha : x.alpha = (capture b).alpha
  points : x.points.map (fun p => p.data.toList) =
    (capture b).points.map (fun p => p.data.toList)
  results : x.results = (capture b).results

theorem Recorded.exact {b : Bool} {x : Reference} (h : Recorded b x) : x = capture b := by
  have inj : Function.Injective (fun w : Bytes => w.data.toList) :=
    fun _ _ he => ByteArray.ext (Array.toList_inj.mp he)
  cases x
  cases hc : capture b
  obtain ⟨ho,hd,hb,hp,hh,ha,hs,hr⟩ := h
  rw [hc] at ho hd hb hp hh ha hs hr
  congr 1
  · exact inj ho
  · exact inj hd
  · exact inj hb
  · exact inj hp
  · exact List.map_injective_iff.mpr inj hs

#assert_axioms query_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Recorded.exact [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
