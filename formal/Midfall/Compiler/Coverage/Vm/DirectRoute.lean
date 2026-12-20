import Midfall.Compiler.Coverage.Vm.DirectRecovered

/-! The typed planner and assembly determine all Direct numerator evidence for a shared verifier build. -/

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

structure DirectRoute (B : Solidity.Bundle) (o : Direct.Product) (fs : Body) : Prop
    extends DirectInputs B o fs where
  vk : o.result.out.plan.vkMptr = o.result.out.plan.memory.vkMptr

theorem TypedDirect.lowered (h : Decider.lower (P := pairingC) gi .direct true = some B.base) :
    ∃ o fs, B.base = .direct o fs ∧ TypedDirect gi.vk.cs gi.E.delta o.result.out.plan o.build := by
  obtain ⟨o,he,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨fs,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · exact ⟨o,fs,(Option.some.inj h).symm,generated (Opening.option_ok he)⟩
  · contradiction

theorem TypedDirect.selected (h : Decider.plan (P := pairingC) gi .direct true = some B) :
    ∃ o fs, B.base = .direct o fs ∧ TypedDirect gi.vk.cs gi.E.delta o.result.out.plan o.build := by
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨B',hb,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
    apply lowered
    rw [(Decider.assembled hb).1]
    exact ha
  · contradiction

theorem Assembly.direct_route (h : Assembly q t gi b cs cfg B)
    (hp : Decider.plan (P := pairingC) gi .direct true = some B) :
    ∃ o fs, DirectRoute B o fs := by
  obtain ⟨o,fs,ho,ht⟩ := TypedDirect.selected hp
  obtain ⟨hg,_,hs⟩ := h.direct_lowered ho
  have hw := h.writes_storage
  have hr := h.plan.resolved
  rw [ho] at hw hr
  have hi : Writes.Image B.base.output.out.plan B.reads o.build := by
    rw [ho]
    exact ht.image hg hs hw
  have hl := ht.text h.frame.initial.key.domain.wf.csDegreeMatches hr h.plan.structured
  exact ⟨o,fs,h.direct_inputs ho hi hl,ht.vk⟩

#assert_axioms TypedDirect.lowered [propext, Classical.choice, Quot.sound] native []
#assert_axioms TypedDirect.selected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.direct_route [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
