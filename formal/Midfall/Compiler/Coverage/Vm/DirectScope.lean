import Midfall.Compiler.Coverage.Vm.ScopeProgram
import Midfall.Compiler.Coverage.Vm.DirectLiteral
import Midfall.Compiler.Coverage.Vm.DirectPermissions

/-! The same typed Direct planner result discharges the literal source certificate, optimized scope, and both numerator permission obligations. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage
open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Release Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
  {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Solidity.Bundle}


open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Direct (Write Build)
open Direct.Structured (Bindings Output bindings)
open Syntax.Access (OptimizerInput)
open Source (Body)
open Optimized.Emit (Generated)
open Midfall.Generator.QuotientFold (sortedNats)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {o : Direct.Product} {db : Build} {fs : Body} {v : Key} {n fuel : Nat}
  {l : Vm.Plan} {D : Bindings} {O : Output} {δ : FrR} {f : Vm.Frame}
  {opts : Optimized.Options} {g : Generated}

open Syntax.Access Permissions
open Source (Body)
open Vm.Execution (vkBase)
variable {key : Option (List UInt8)} {ξ : Funs} {xs : Vars} {heap : Heap}

theorem DirectRoute.optimized_scope (hr : DirectRoute B o fs) (hs : Tuned.Shape o.build fs g) :
    Syntax.Typing.OptimizedScope o.build g.body :=
  Tuned.Lexical.full hr.geometry hs

theorem DirectRoute.literal_certificate (hr : DirectRoute B o fs)
    (h : Assembly q t gi b cs cfg B) (hp : Decider.plan (P := pairingC) gi .direct true = some B) :
    Syntax.LiteralDirect.Certificate o.build
      (Callback.weighted o.build.layout B.pieces.terms.toList) := by
  obtain ⟨o',fs',ho,ht⟩ := TypedDirect.selected hp
  obtain ⟨rfl,rfl⟩ := Solidity.Artifact.direct.inj (hr.base.symm.trans ho)
  have he := h.plan.resolved
  rw [hr.base] at he
  have hl := ht.text h.frame.initial.key.domain.wf.csDegreeMatches he h.plan.structured
  obtain ⟨_,hs⟩ := h.direct_stream hr.base
  exact hr.geometry.image.parsed h.plan.resolved hs h.direct_columns h.writes_suitable
    (h.direct_terms hr.base).1 hl

theorem DirectRoute.literal_permissions (hr : DirectRoute B o fs)
    (h : Assembly q t gi b cs cfg B) (hv : boundary ≤ vkBase B.base.output.out.plan) :
    Runs key boundary ξ xs heap (Solidity.closed B.base (Solidity.numerator B.base))
      (Same xs) 1600000 := by
  rw [hr.base]
  exact Permission.DirectPass.literal_closed hr.geometry.image hr.geometry.supported
    hr.geometry.bounds h.writes_suitable hr.family hv

theorem DirectRoute.optimized_permissions (hr : DirectRoute B o fs)
    (h : Assembly q t gi b cs cfg B) (hv : boundary ≤ vkBase B.base.output.out.plan)
    (hs : Tuned.Shape o.build fs g) :
    Runs key boundary ξ xs heap (Optimized.program o.build g.body) (Same xs) 1600000 :=
  Permission.DirectPass.permissions hr.geometry.image hr.geometry.supported
    hr.geometry.bounds h.writes_suitable hr.family hv hs

#assert_axioms DirectRoute.optimized_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms DirectRoute.literal_certificate [propext, Classical.choice, Quot.sound] native []
#assert_axioms DirectRoute.literal_permissions [propext, Classical.choice, Quot.sound] native []
#assert_axioms DirectRoute.optimized_permissions [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
