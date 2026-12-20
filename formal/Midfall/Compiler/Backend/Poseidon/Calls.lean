import Midfall.Compiler.Backend.Poseidon.Setup
import Midfall.Compiler.Backend.Poseidon.Native
import Midfall.Compiler.Backend.Witness
import Midfall.Compiler.WidenedWitness.PoseidonPublic

/-!
The two concrete Poseidon calls and their relationship to any of the
inline builds certified by the compiler. Both canonical setup formats
initialize the same context for these calls.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1cellModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1cellModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

def samples : Sample.Inputs := ⟨proof,invalid,u,calldata,changed⟩

theorem pair : Sample.Pair request samples := by
  refine ⟨rfl,call_sizes.2.2,accepted,rejected,?_⟩
  intro fuel t a h
  exact encodings (out := a.out) (Codegen.certified h).schedule

theorem from_build {t : Codegen.Target} {fuel : Nat} {a : Release.Artifact}
    (ht : Coverage.Legal (Coverage.inlineTarget t))
    (h : Codegen.generate fuel input t = some a) :
    Sample.Complete request samples publicPoint t fuel :=
  Sample.both (qvm_advertised.change ht) pair publicPoint_bytes h

#assert_axioms pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms from_build [propext, Classical.choice, Quot.sound] native []

end F1
end Midfall.CheckedGenerator.Backend
