import Midfall.Compiler.Backend.Laws
import Midfall.Compiler.Constructor.Profile
import Midfall.Compiler.Input

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))


/-- The replay model, available for every key, plan, and set of flags. -/
abbrev Input := GenInput r G₁z G2fold G₁z

/-- Select the same executable codecs used by NativeReplay. -/
def install (gi : Input) : Input :=
  { gi with E := { gi.E with g1 := g1CodecC }, encG2 := g2foldToEip }

theorem points (gi : Input) (Q : G₁z) :
    pointCheck ((install gi).E.g1.toEip Q) = true :=
  (pointCheck_iff _).mpr (holds.g1Valid Q)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem aligned (gi : Input) : Constructor.Aligned (install gi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change g1zToEip 1 = _
    decide +kernel
  · change g1zToEip g1zGen = _
    decide +kernel
  · change g1zToEip g1zGen⁻¹ = _
    decide +kernel
  · change g1zToEip (g1zGen * g1zGen) = _
    decide +kernel
  · change g2foldToEip 1 = _
    decide +kernel
  · change g2foldToEip (g2foldExp 1) = _
    decide +kernel

#assert_axioms points [propext, Classical.choice, Quot.sound] native []
#assert_axioms aligned [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend
