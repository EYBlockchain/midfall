import Midfall.Compiler.Coverage.VkHeader

/-! Exact SRS fingerprint success. The preimage begins with the domain
tag and the 8-byte length. The G2 generator, positive scaled G2 and
weighted G1 commitment contribute 8, 8 and 4 words respectively. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkFingerprintG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkFingerprintG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


def putWords (acc : Bytes) (ws : List Word256) : Bytes :=
  ws.foldl (fun a w => a.append (wordToBytesBE w)) acc

theorem putWords_size (acc : Bytes) (ws : List Word256) :
    (putWords acc ws).size = acc.size + 32*ws.length := by
  induction ws generalizing acc with
  | nil => simp [putWords]
  | cons w ws ih =>
    change (putWords (acc ++ wordToBytesBE w) ws).size = _
    rw [ih,ByteArray.size_append,Midfall.LoweringV2.wordToBytesBE_size,List.length_cons]
    omega

def preimage (i : Inputs) (g : G₁z) : Bytes :=
  let start := asciiBytes "halo2-solidity-verifier-srs-v1" ++ natToBytesBE i.params.gLagrange.length 8
  let base := putWords start (encodeG2 i.params.g2)
  let scaled := putWords base (encodeG2 i.params.sG2)
  putWords scaled (words (encodeG1 g))

theorem preimage_size (i : Inputs) (g : G₁z) : (preimage i g).size = 678 := by
  simp only [preimage,putWords_size,ByteArray.size_append,natToBytesBE_size,size_g2]
  rfl

theorem preimage_ok (i : Inputs) (g : G₁z) :
    srsFingerprintPreimage Release.Pinned.codecs i g = .ok (preimage i g) := by
  unfold srsFingerprintPreimage
  dsimp only
  rw [g2,g2,g1]
  rfl

def fingerprintBytes (i : Inputs) : Bytes :=
  preimage i (srsTauCommitment i.params.gLagrange i.vk.domain.getOmega)

def fingerprint (i : Inputs) : H256 := keccak256 (fingerprintBytes i)

theorem fingerprint_ok (i : Inputs) :
    srsFingerprint Release.Pinned.codecs i = .ok (fingerprint i) := by
  unfold srsFingerprint
  dsimp only
  rw [preimage_ok]
  rfl

theorem fingerprint_size (i : Inputs) : (fingerprintBytes i).size = 678 :=
  preimage_size _ _

end Vk

#assert_axioms Vk.putWords_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.preimage_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.preimage_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.fingerprint_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.fingerprint_size [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

