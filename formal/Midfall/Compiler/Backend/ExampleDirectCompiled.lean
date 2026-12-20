import Midfall.Compiler.Backend.ExampleAligned

/-!
Full Direct source-checker success at the first compiler stage.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance directOkModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance directOkModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000


noncomputable def parsedDirect := (Text.direct dOutput.build).val.getD []

theorem parsedDirect_eq : Direct.parse dOutput.build = some parsedDirect := by
  obtain ⟨_,_,fs,hf⟩ := parse_ok qOutput_gen dOutput_gen
  rw [parsedDirect,← (Text.direct dOutput.build).property,hf]
  rfl

noncomputable def loweredD : Artifact := .direct dOutput parsedDirect

theorem directNumerator : direct.numerator = Solidity.numerator loweredD := by kernel_rfl

theorem directAligned : Aligned loweredD direct :=
  ⟨dKey_ok dOutput_gen,d_emitted,d_source,d_pins,directNumerator⟩

theorem directCompiled (fuel : Nat) : Solidity.compile fuel input .direct = some loweredD :=
  (direct_iff fuel dOutput_gen parsedDirect_eq).mpr directAligned.check

#assert_axioms directCompiled [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
