import Midfall.Compiler.Backend.Poseidon.Input
import Midfall.Compiler.WidenedWitness.PoseidonWire
import Midfall.Compiler.WidenedWitness.Replay
import Midfall.Compiler.Coverage.Key

/-! The input fixes the same wire shape independently of the engine. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.F1

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM Midfall.CheckedGenerator

local instance widenedG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance widenedG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open WidenedWitness

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

theorem counts : Counts input 19 48 3 := by
  constructor <;> decide +kernel

theorem circuit : Coverage.Circuit key 1 := by
  apply (Coverage.circuit_iff _ _).mp
  decide +kernel

variable {out : CertOut}

theorem encodings (h : NativeSchedule.check input.vk out.out.plan.proofLayout = true) :
    Decider.Enc input out proof u = .ok calldata ∧
      Decider.Enc input out invalid u = .ok changed :=
  ⟨packet.encoded rfl rfl counts h, changed_packet.encoded rfl rfl counts h⟩

#assert_axioms counts [propext, Classical.choice, Quot.sound] native []
#assert_axioms circuit [propext, Classical.choice, Quot.sound] native []
#assert_axioms encodings [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.F1
