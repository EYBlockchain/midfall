import Midfall.Compiler.Backend.Poseidon.Basis

/-!
The complete public F1 input in the pinned compiler's request format.
Proofs use the deployment field and the actual G1 codec.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1inputModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1inputModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

def request : Release.Pinned.Request :=
  { key, basis, sG2 := Multiplicative.ofAdd trapdoor, instances := 1 }

def input : Input := request.input

def raw : Bytes := Request.encode request

theorem parsed : Request.decode raw = some request := Request.decode_iff.mpr rfl

theorem profile : profileCheck input = true := by
  unfold profileCheck
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro p _
  exact Backend.points input p

theorem admissible : Release.admissible input = true := by
  unfold Release.admissible
  rw [profile]
  decide +kernel

#assert_axioms parsed [propext, Classical.choice, Quot.sound] native []
#assert_axioms admissible [propext, Classical.choice, Quot.sound] native []

end F1
end Midfall.CheckedGenerator.Backend
