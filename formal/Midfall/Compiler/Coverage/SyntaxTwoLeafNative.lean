import Midfall.Compiler.Coverage.SyntaxTwoLeafCoordinates
import Midfall.Compiler.Coverage.SyntaxTwoLeafGoodPoints
import Midfall.Compiler.Coverage.SyntaxTwoLeafBadPoints
import Midfall.Compiler.Coverage.Vm.TwoLeafModel
import Midfall.Compiler.Backend.Poseidon.Verdict

/-! The two independently exported proofs, actual verification environment and transcript. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

def proof (b : Bool) : Bytes := if b then Good.proof else Bad.proof

def instances (b : Bool) : Array (Fr r) := if b then Good.instances else Bad.instances

def calldata (b : Bool) : Bytes := if b then Good.calldata else Bad.calldata

def opening (b : Bool) : G₁z := if b then Good.point33 else Bad.point33

def points (b : Bool) : List G₁z := if b then Good.points else Bad.points

def native (b : Bool) : Backend.F1.Result :=
  (prepare (Gₜ := G₁z) Backend.F1.input.E Features.solidity key [[1]]
    [[(instances b).toList]]).run (Transcript.initFromBytes (proof b))

theorem native_eq (b : Bool) (t : Decider.Target) :
    native b = (prepare (Gₜ := G₁z) (model t).E Features.solidity (model t).vk [[1]]
      [[(instances b).toList]]).run (Transcript.initFromBytes (proof b)) := rfl

theorem opening_eq (b : Bool) : g1zPair (opening b) = outerLeft b := by
  cases b <;> decide +kernel

#assert_axioms native_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms opening_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
