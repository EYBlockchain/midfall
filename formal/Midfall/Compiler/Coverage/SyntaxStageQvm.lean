import Midfall.Compiler.Coverage.SyntaxStageBudget

/-! QVM compilation succeeds on the explicit geometry and size envelope, including the actual pin probe. -/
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

open YulSemantics (hoist)
open Syntax.Access Permissions
open Syntax.Envelope

variable {key : Option (List UInt8)} {fs : Funs} {whole : Source.Body} {xs : Vars} {heap : Heap}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}
    {v : Decider.Variant} {fuel : Nat} {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

open Vm.Execution (vkBase)
open Decider (routineCheck functions preload carryCode parsing afterRows afterKey)


variable {pin : Evaluator.Pin} {built : Decider.Build}

theorem attempt_suffices (ha : Advertised t q) (hd : q.Denotes t gi)
    (ht : t.pin = none)
    (hc : Decider.attempt fuel gi t true = some built) :
    ∃ a, Decider.generate fuel gi t = some a := by
  have he := ha.admitted hd
  cases t with
  | external => contradiction
  | qvm | direct | optimized =>
    simp only [Decider.generate,he,ite_true,Decider.choose,hc]
    generalize Decider.attempt fuel gi _ false = f
    cases f <;> exact ⟨_,rfl⟩

theorem inlineGenerated (ha : Advertised .qvm q) (hd : q.Denotes .qvm gi)
    (hu : Rotation.Fits q.key q.instances) (hf : Adequate q .qvm fuel) :
    ∃ a, Decider.generate fuel gi .qvm = some a := by
  obtain ⟨b,cs,hi,hn,hs⟩ := Rotation.wide ha hd hu
  obtain ⟨B,hb⟩ := Relative.plan_wide ha hd hi hn hs
  obtain ⟨cfg,h⟩ := hb.assembly hd rfl (Decider.accepted_ok (ha.accepted hd).1) hi hs
  obtain ⟨out,bs,hp⟩ := h.pcsTotal hs
  exact attempt_suffices ha hd rfl
    (h.attempted ha hb.planned hp (h.inlineEmitted hp hb) rfl
      (Coverage.External.inline_evaluate fuel h hb) (h.measuredEnough ha hs hb.planned hf))

theorem pinnedGenerated (ha : Advertised (.external pin) q)
    (hd : q.Denotes (.external pin) gi)
    (hu : Rotation.Fits q.key q.instances) (hf : Adequate q (.external pin) fuel) :
    ∃ a, Decider.generate fuel gi (.external pin) = some a := by
  obtain ⟨b,cs,hi,hn,hs⟩ := Rotation.wide ha hd hu
  obtain ⟨B,cfg,ext,a,hb⟩ := Coverage.External.available fuel ha hd hi hn hs
  obtain ⟨out,bs,hp⟩ := hb.assembly.pcsTotal hs
  have hh := hb.assembly.attempted ha hb.plan hp (hb.emitted hp) hb.select hb.valid
      (hb.assembly.measuredEnough ha hs hb.plan hf)
  simp only [Decider.generate,ha.admitted hd,ite_true]
  exact ⟨_,hh⟩

#assert_axioms attempt_suffices [propext, Classical.choice, Quot.sound] native []
#assert_axioms inlineGenerated [propext, Classical.choice, Quot.sound] native []
#assert_axioms pinnedGenerated [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
