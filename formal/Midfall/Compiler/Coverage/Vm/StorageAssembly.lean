import Midfall.Compiler.Coverage.Vm.GuardsAssembly
import Midfall.Compiler.Coverage.Vm.Geometry

/-! The verifier assembly determines safe memory for the guard prefix in every quotient mode. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage
open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Release Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
  {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Solidity.Bundle}

theorem Assembly.writes_storage (h : Assembly q t gi b cs cfg B) :
    Writes.Storage B.base.output.out.plan B.reads cfg.quotientStateWords :=
  Writes.storage_reserved h.frame.initial h.frame.origin h.frame.allocated h.plan.resolved
    h.frame.length h.frame.points h.frame.capacity h.realized.reserve.state h.realized.reserve.stack

#assert_axioms Assembly.writes_storage [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
