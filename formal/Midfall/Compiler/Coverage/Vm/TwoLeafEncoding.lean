import Midfall.Compiler.Coverage.Vm.TwoLeafKey
import Midfall.Compiler.WidenedWitness.G2

/-! A checked computation links the public test scalar to the G2 coordinates, the inverse in the pairing queries and both exported compressed encodings. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Lean

def scaled : G2fold := Multiplicative.ofAdd testScalar

/-- The two G2 slots, in order, from the public two-leaf outer pairing input. -/
def generatorCoordinates : WidenedWitness.G2.Point :=
  ((0x24aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8,
    0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e),
   (0xce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801,
    0x606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be))

def negScaledCoordinates : WidenedWitness.G2.Point :=
  ((0x183656c23a397cfa224f560cee68e24f7774e7d5988d66e8487674d4829c9eae48f54daf9fcaca151a6dc8bc03168c14,
    0x11f587467849b0e26733d6b5d1a454852ffd77ccafd3cc5abe5159bff099d9df8ea12897be6d79cfec483f0dd515917a),
   (0x7cab5ab0ad175b2fd22c2a074fddd7aefb976e6a6c9c9a420099556651698f5597e590c002582668def52d8c6e3c032,
    0x5b517d7f8a731cfdae21e56c94fdbad65486578da913f9686d3495d68c98dad50d4e7067481fd7bcfe4a80c5489ac64))

def scaledCoordinates := affineNeg fp2Ops negScaledCoordinates

def generatorBytes := g2PointBytes generatorCoordinates
def scaledBytes := g2PointBytes scaledCoordinates
def negScaledBytes := g2PointBytes negScaledCoordinates

local syntax "twoLeafG2Advice%" : term
local elab_rules : term
  | `(twoLeafG2Advice%) => return toExpr (WidenedWitness.G2.advice scaled)

theorem generator_coordinates : (g2foldFrame (g2foldExp 1)).1 = generatorCoordinates := by
  rw [WidenedWitness.G2.frame _ []]
  decide +kernel

theorem scaled_coordinates : (g2foldFrame scaled).1 = scaledCoordinates := by
  rw [WidenedWitness.G2.frame _ (twoLeafG2Advice%)]
  decide +kernel

/-- Checked public point used in the actual request. -/
def publicPoint : Ceremony.Point :=
  ⟨scaledCoordinates,by rw [← scaled_coordinates]; exact Ceremony.readG2_point scaled⟩

theorem publicPoint_bytes : publicPoint.bytes = g2foldToEip scaled :=
  congrArg g2PointBytes scaled_coordinates.symm

theorem exported_g2 :
    g2foldToEip (g2foldExp 1) = generatorBytes ∧ g2foldToEip scaled = scaledBytes ∧
    g2foldToEip scaled⁻¹ = negScaledBytes := by
  have hn : publicPoint.neg = negScaledBytes := by decide +kernel
  exact ⟨congrArg g2PointBytes generator_coordinates,publicPoint_bytes.symm,
    (Ceremony.Point.neg_eq publicPoint_bytes).symm.trans hn⟩

#assert_axioms generator_coordinates [propext, Classical.choice, Quot.sound] native []
#assert_axioms scaled_coordinates [propext, Classical.choice, Quot.sound] native []
#assert_axioms publicPoint_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms exported_g2 [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
