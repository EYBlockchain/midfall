import Midfall.Compiler.Coverage.SyntaxTwoLeafReference

/-! List-based checking of byte concatenations in the exported trace. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Midfall.LoweringV3

theorem byteAppend : bytesAppend = Backend.F1.Fast.append := by
  funext a b
  apply ByteArray.ext
  apply Array.toList_inj.mp
  change (a.data ++ b.data).toList = a.data.toList ++ b.data.toList
  rw [Array.toList_append]

def packedFrame : {f // frame = f} :=
  ⟨_,by
    delta frame pairingFrame g1PointBytes generatorBytes negScaledBytes g2PointBytes fpCoordBytes
    rw [byteAppend,(show bytesNatBE = natToBytesBE from funext fun _ => funext fun _ => bytesNatBE_eq_natToBytesBE _ _),Backend.F1.Fast.encode_eq]⟩

def packedMessage : {f // message = f} :=
  ⟨_,by
    delta message g1PointBytes fpCoordBytes
    rewrite [byteAppend,(show bytesNatBE = natToBytesBE from funext fun _ => funext fun _ => bytesNatBE_eq_natToBytesBE _ _),Backend.F1.Fast.encode_eq]
    rw [(show (@HAppend.hAppend Bytes Bytes Bytes _) = Backend.F1.Fast.append from
      Backend.F1.Fast.append_eq)]⟩

def packedCapture : {f // capture = f} :=
  ⟨_,by
    delta capture
    rw [packedFrame.property,packedMessage.property,Backend.F1.Fast.repr.property]⟩

#assert_axioms byteAppend [propext, Classical.choice, Quot.sound] native []
#assert_axioms packedFrame [propext, Classical.choice, Quot.sound] native []
#assert_axioms packedMessage [propext, Classical.choice, Quot.sound] native []
#assert_axioms packedCapture [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
