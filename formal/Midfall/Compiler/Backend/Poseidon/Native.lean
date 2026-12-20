import Midfall.Compiler.Backend.Poseidon.Verdict

/-!
Closed native verifier verdicts for the exact F1 binary and changing
only the final point. The public scalar and setup are identical.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1nativeModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1nativeModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

theorem proof_rows : observed point_20 right (preparedFast.val proof) = true := by decide +kernel

theorem accepted : Solidity.Native input proof u :=
  (verdict proof point_20 right sums leftScale proof_rows).mpr positive

#assert_axioms accepted [propext, Classical.choice, Quot.sound] native []


theorem invalid_rows : observed 1 revised (preparedFast.val invalid) = true := by decide +kernel

theorem rejected : ¬ Solidity.Native input invalid u :=
  fun h => negative ((verdict invalid 1 revised sums' [] invalid_rows).mp h)

#assert_axioms rejected [propext, Classical.choice, Quot.sound] native []

end F1
end Midfall.CheckedGenerator.Backend
