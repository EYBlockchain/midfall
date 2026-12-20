import Midfall.Compiler.Coverage.Vm.TwoLeafEncoding

/-! Check the exact generator, scaled point and scalar records for the decider and leaf setup. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Lean

private def publicParameter (k : String) (n : Nat) : Except String Bytes := do
  let j ← jParse Export.paramsText
  jHexBytes (← jString j k) n

local syntax "twoLeafParameter%" str num : term
local elab_rules : term
  | `(twoLeafParameter% $k:str $n:num) => do
    let .ok bs := publicParameter k.getString n.getNat | throwError "invalid test parameter {k}"
    return toExpr (bs.data.toList.map UInt8.toNat)

private def pack (ns : List Nat) : Bytes := ⟨⟨ns.map Nat.toUInt8⟩⟩

/-- BLS12-381 compressed coordinates for the finite G2 points in this
capture. The larger extension coefficient is serialized first. The sign
is the lexicographic sign of the nonzero y coordinate. -/
def compressedG2 (p : WidenedWitness.G2.Point) : Bytes :=
  let y := if p.2.2 = 0 then p.2.1 else p.2.2
  let flags := 2^383 + if y > blsP-y then 2^381 else 0
  bytesAppend (natToBytesBE (p.1.2 + flags) 48) (natToBytesBE p.1.1 48)

def outerG2 : Bytes := pack (twoLeafParameter% "g2_compressed_hex" 96)
def outerScaled : Bytes := pack (twoLeafParameter% "s_g2_compressed_hex" 96)
def leafG2 : Bytes := pack (twoLeafParameter% "ivc_g2_compressed_hex" 96)
def leafScaled : Bytes := pack (twoLeafParameter% "ivc_s_g2_compressed_hex" 96)
def publicScalarBytes : Bytes := pack (twoLeafParameter% "trapdoor_s_be_hex" 32)

theorem parameters :
    natToBytesBE scaled.toAdd.val 32 = publicScalarBytes ∧
    compressedG2 generatorCoordinates = outerG2 ∧
    compressedG2 scaledCoordinates = outerScaled ∧
    outerG2 = leafG2 ∧ outerScaled = leafScaled := by decide +kernel

theorem compressed_export :
    compressedG2 (g2foldFrame (g2foldExp 1)).1 = outerG2 ∧
    compressedG2 (g2foldFrame scaled).1 = outerScaled ∧
    compressedG2 (g2foldFrame (g2foldExp 1)).1 = leafG2 ∧
    compressedG2 (g2foldFrame scaled).1 = leafScaled := by
  obtain ⟨_,hg,hp,eg,ep⟩ := parameters
  rw [generator_coordinates,scaled_coordinates]
  exact ⟨hg,hp,hg.trans eg,hp.trans ep⟩

#assert_axioms parameters [propext, Classical.choice, Quot.sound] native []
#assert_axioms compressed_export [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
