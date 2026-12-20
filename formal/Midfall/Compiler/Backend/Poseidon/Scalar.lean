import Midfall.Compiler.Backend.Poseidon.Bytes
import Midfall.Compiler.WidenedWitness.Flat

/-!
Byte-level scalar reads and writes for fast kernel reduction.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1scalarModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1scalarModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

namespace Fast

def big (n : Nat) : Nat → List UInt8 → List UInt8
  | 0,acc => acc
  | k+1,acc => big (n/256) k (Nat.toUInt8 (n % 256) :: acc)

theorem big_chars (n k : Nat) (b : Bytes) :
    (natToBytesLowFirst.go n k b).data.toList.reverse = big n k b.data.toList.reverse := by
  induction k generalizing n b with
  | zero => rfl
  | succ k ih =>
    simp [natToBytesLowFirst.go,ih,big]

def encode (n k : Nat) : Bytes := ⟨⟨big n k []⟩⟩

theorem encode_eq : natToBytesBE = encode := by
  funext n k
  apply ByteArray.ext
  apply Array.toList_inj.mp
  exact big_chars n k Bytes.empty

theorem little_eq : bytesToNatLE = fun bs => ofLowDigits 256 (bs.data.toList.map UInt8.toNat) :=
  funext bytesToNatLE_eq_ofLowDigits

def scalar : {f // @hashableFr = f} :=
  ⟨_,by
    delta hashableFr frOfRepr? frToInputBE
    rw [little_eq,encode_eq]⟩

#assert_axioms scalar [propext, Quot.sound] native []

end Fast


namespace Fast

def eip (q : G₁z) : Bytes :=
  let pt := g1zPair q
  append (append eipPad (encode pt.1 fpBytes)) (append eipPad (encode pt.2 fpBytes))

theorem eip_eq : g1CodecC.toEip = eip := by
  have h : bytesAppend = append := by
    funext a b
    apply ByteArray.ext
    apply Array.toList_inj.mp
    change (a.data ++ b.data).toList = a.data.toList ++ b.data.toList
    rw [Array.toList_append]
  funext q
  change g1PointBytes (g1zPair q) = eip q
  simp only [g1PointBytes,fpCoordBytes,h,bytesNatBE_eq_natToBytesBE,encode_eq,eip]

def repr : {f // WidenedWitness.compress = f} :=
  ⟨_,by delta WidenedWitness.compress; rw [encode_eq]⟩

def readPoint (b : Bytes) : List G₁z → Option G₁z
  | [] => g1CodecC.ofCompressed? b
  | p :: ps =>
    if b.data.toList = (repr.val (g1zPair p)).data.toList then some p
    else readPoint b ps

theorem readPoint_eq (b : Bytes) (xs : List G₁z) : cached b xs = readPoint b xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [cached, readPoint, WidenedWitness.compressed_eq, ← repr.property, ih]

def fromWire (b : Bytes) := readPoint b (1 :: points)

theorem fromWire_eq : decode = fromWire := funext (fun _ => readPoint_eq _ _)

def quick : VerifierEnv r G₁z G2fold G₁z :=
  { env with g1 := {env.g1 with toEip := eip, ofCompressed? := fromWire} }

theorem quick_eq : env = quick := by
  unfold quick
  rw [← eip_eq,← fromWire_eq]
  rfl

#assert_axioms quick_eq [propext, Classical.choice, Quot.sound] native []

end Fast

end F1
end Midfall.CheckedGenerator.Backend
