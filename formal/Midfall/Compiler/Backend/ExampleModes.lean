import Midfall.Compiler.Backend.ExamplePayload

/-!
Concrete success of the Direct quotient compiler. For the QVM we also
obtain the complete bytecode certificate and isolate the remaining
program-wide source checks in an equivalence.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance modeCheckModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance modeCheckModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example


private def finite (gi : Input) (o : CertOut) : Bool :=
  let R := renderOf gi o
  layoutCheck R && environmentCheck R &&
    wireCheck R && decide (callSize R < 2 ^ 36) &&
    decide (o.out.plan.vk.len < 2 ^ 200)

def finiteChecks (gi : Input) : Bool :=
  match Midfall.Generator.Certified.generate gi, Direct.generate gi with
  | .ok q,.ok d =>
      countBoundB gi &&
      finite gi q && stackCheck q && Vm.validate gi.vk q.out.plan &&
      finite gi d.result && decide (Direct.Specific d) && Vm.arities gi.vk d.result.out.plan
  | _,_ => false

set_option maxRecDepth 8192 in
theorem checked : finiteChecks input = true := by
  rw [← input_eq]
  decide +kernel

#assert_axioms checked [propext, Classical.choice, Quot.sound] native []


private theorem checked_shared {o : CertOut} (h : finite input o = true)
    (hp : payloadCheck (renderOf input o) = true) :
    Shared input o ∧ o.out.plan.vk.len < 2 ^ 200 := by
  have ha := admissible
  simp only [Release.admissible, Bool.and_eq_true] at ha
  simp only [finite, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨lay,env⟩,wire⟩,sz⟩,bound⟩ := h
  exact ⟨(checkShared_iff _ _).mp (by
    simp only [checkShared, ha.1.1.1, ha.1.1.2, env, hp, lay, wire, sz, decide_true, Bool.and_true]),
    bound⟩

structure QuotientChecks (q : CertOut) (d : Direct.Product) : Prop where
  qvm : Shared input q
  counts : countBoundB input = true
  stack : stackCheck q = true
  valid : Vm.validate input.vk q.out.plan = true
  vmSmall : q.out.plan.vk.len < 2 ^ 200
  direct : Direct.compile input = some d
  directSmall : d.result.out.plan.vk.len < 2 ^ 200

theorem checked_outputs {q : CertOut} {d : Direct.Product}
    (hq : Generates input q) (hd : Direct.generate input = .ok d) :
    QuotientChecks q d := by
  obtain ⟨qp,dp⟩ := checked_keys hq hd
  have h := checked
  unfold Generates at hq
  simp only [finiteChecks, hq, hd, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨counts,qf⟩,stack⟩,vm⟩,df⟩,spec⟩,arity⟩ := h
  obtain ⟨qs,qb⟩ := checked_shared qf qp
  obtain ⟨ds,db⟩ := checked_shared df dp
  exact ⟨qs,counts,stack,vm,qb,
    (Direct.compile_iff _ _).mpr ⟨⟨Direct.generated hd,ds,spec,arity⟩,hd⟩,db⟩

theorem vm_iff {q : CertOut} {d : Direct.Product} (fuel : Nat)
    (hq : Generates input q) (h : QuotientChecks q d) :
    Vm.compile fuel input = some q ↔ programChecks fuel (renderOf input q) = true := by
  refine (Vm.compile_iff fuel input q).trans ⟨?_,?_⟩
  · intro e
    obtain ⟨_,_,_,_,_,_,_,_,_,hp⟩ := (compileVm_iff fuel input q).mp e.1
    exact hp
  · intro hp
    exact ⟨(compileVm_iff fuel input q).mpr
      ⟨hq,(profileCheck_iff _).mpr h.qvm.shape,h.qvm.metadata,h.counts,h.stack,
        h.qvm.layout,h.qvm.size,(environmentCheck_iff _).mpr h.qvm.env,
        (payloadCheck_iff _).mpr h.qvm.key,hp⟩,(Vm.validate_iff _ _).mp h.valid⟩

theorem quotient_witness :
    ∃ q d, Generates input q ∧ Direct.compile input = some d ∧ QuotientChecks q d ∧
    (∃ p rows c a, Vm.Certificate input.vk q.out.plan p rows c a) ∧
    (∀ fuel, Vm.compile fuel input = some q ↔ programChecks fuel (renderOf input q) = true) := by
  obtain ⟨⟨q,hq⟩,⟨d,hd⟩⟩ := generated
  have h := checked_outputs hq hd
  exact ⟨q,d,hq,h.direct,h,(Vm.validate_iff _ _).mp h.valid,fun fuel => vm_iff fuel hq h⟩

#assert_axioms checked_outputs [propext, Classical.choice, Quot.sound] native []
#assert_axioms quotient_witness [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
