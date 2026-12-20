import Midfall.Compiler.Coverage.Vm.DirectRoute

/-! Both Direct selections pass the verifier arithmetic checks for the exact bodies returned by the emitter. -/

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

theorem DirectRoute.literal_verified (hr : DirectRoute B o fs)
    (ht : Writes.Suitable B.base.output.out.plan B.reads B.pieces) :
    Solidity.verifiedArithmetic gi B.reads B.pieces B.base = true := by
  have hg := hr.geometry
  have hv := (Interpret.Path.of_image hg.image).verified rfl hg.supported ht.terms
    (constTableOf o.result.out.model) (show 403 ≤ 2048 by decide)
  rw [hr.base]
  change (decide (ptrAddr o.result.out.plan.vkMptr = ptrAddr o.result.out.plan.memory.vkMptr) &&
    Direct.Structured.verify 2048 (constTableOf o.result.out.model) o.build fs B.reads B.pieces) = true
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨congrArg ptrAddr hr.vk,by rw [hr.family]; exact hv⟩

theorem Assembly.direct_evaluate (h : Assembly q .direct gi b cs cfg B)
    (hp : Decider.plan (P := pairingC) gi .direct true = some B) (fuel : Nat) :
    Decider.select B .direct = some .literal ∧ Decider.evaluate fuel gi B .literal = true := by
  obtain ⟨o,fs,hr⟩ := h.direct_route hp
  have hc := External.linked h.planned h.denotes h.plan .direct
  simp only [Decider.evaluate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨rfl,hc,hr.literal_verified h.writes_suitable⟩

theorem DirectRoute.optimized (hr : DirectRoute B o fs)
    (h : Assembly q (.optimized opts) gi b cs cfg B)
    (hop : options opts) (hf : 132000 ≤ fuel) :
    ∃ g, Optimized.Emit.translate o.build (constTableOf o.result.out.model) fs opts = some g ∧
      Tuned.Shape o.build fs g ∧
      Decider.select B (.optimized opts) = some (.optimized o.build g.body) ∧
      Decider.evaluate fuel gi B (.optimized o.build g.body) = true := by
  have hg := hr.geometry
  obtain ⟨g,ht,hs,hv⟩ := Tuned.generate_verified hg.image hg.supported hg.bounds
    h.writes_suitable hr.family hop hf (constTableOf o.result.out.model)
  have hc := External.linked h.planned h.denotes h.plan (.optimized hr.base ht)
  refine ⟨g,ht,hs,?_,?_⟩
  · simp only [Decider.select,hr.base,ht]; rfl
  · simp only [Decider.evaluate,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hc,by rw [hr.base]; exact congrArg ptrAddr hr.vk,hv⟩

theorem Assembly.optimized_evaluate (h : Assembly q (.optimized opts) gi b cs cfg B)
    (hp : Decider.plan (P := pairingC) gi .direct true = some B)
    (hop : options opts) (hf : 132000 ≤ fuel) :
    ∃ o fs g, DirectRoute B o fs ∧
      Optimized.Emit.translate o.build (constTableOf o.result.out.model) fs opts = some g ∧
      Tuned.Shape o.build fs g ∧
      Decider.select B (.optimized opts) = some (.optimized o.build g.body) ∧
      Decider.evaluate fuel gi B (.optimized o.build g.body) = true := by
  obtain ⟨o,fs,hr⟩ := h.direct_route hp
  obtain ⟨g,hg⟩ := hr.optimized h hop hf
  exact ⟨o,fs,g,hr,hg⟩

#assert_axioms DirectRoute.literal_verified [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.direct_evaluate [propext, Classical.choice, Quot.sound] native []
#assert_axioms DirectRoute.optimized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.optimized_evaluate [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
