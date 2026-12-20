import Midfall.Compiler.Coverage.Flow.AccessKeyLowered
import Midfall.Compiler.Coverage.SyntaxKeyScope

/-! The actual verification key source parses and passes scope checks for both quotient modes. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

noncomputable section

variable {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}

theorem Assembly.keyParsed (h : Assembly q t gi b cs cfg B) :
    Syntax.Key.Parsed B.base.output.out.plan.vk (sources B.base.output).2 := by
  have he := Flow.KeyEmission.lowered h.plan.lowered
  have hc := Flow.KeyEmission.comments he h.realized.key
  have hl := h.realized.short
  exact Syntax.Key.parse hc (by change 1 + B.base.output.out.plan.vk.len < 2^200; omega)
    h.realized.key.mptr

#assert_axioms Assembly.keyParsed [propext, Classical.choice, Quot.sound] native []
end

end Midfall.CheckedGenerator.Coverage
