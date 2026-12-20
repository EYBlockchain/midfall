import Midfall.Compiler.Coverage.External.Available
import Midfall.Compiler.Coverage.Vm.RuntimeCheck
import Midfall.Compiler.Coverage.Rotation.Envelope

/-! Generic QVM selection and arithmetic success from native layout assumptions. The final evaluator is always the one selected by the real public probe. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}

namespace External

open Midfall.Generator.PlanNew (pn)
open Flow (Origin pn_offset offset_add Hits get_shared Upper Planned)
open Solidity (Parameters Artifact Bundle)
variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}
  {o : CertOut} {ar : Solidity.Artifact} {pv : PlanView} {m : Model}
  {B : Bundle} {k b : Nat} {cs : Array Nat}

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open Midfall.Generator.QuotientFold
open Decider (Variant)
variable {ext : QuotientExternal} {pin : Evaluator.Pin} {a : PlannedQuotient} {v : Variant}

open Evaluator (compactModel renderWith checkSource stream)




theorem fallback (fuel : Nat) (h : Advertised (.external pin) q)
    (hd : q.Denotes (.external pin) gi)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (hn : Payload.Space gi.cfg.numInstances)
    (hs : Payload.Sites gi.vk b cs) :
    ∃ B cfg ext a, Available fuel q pin gi b cs true B cfg ext a := by
  obtain ⟨B,hb⟩ := Relative.plan_wide h hd hi hn hs
  obtain ⟨cfg,hc⟩ := hb.assembly hd rfl (Decider.accepted_ok (h.accepted hd).1) hi hs
  obtain ⟨ext,a,hw⟩ := window hc hb
  obtain ⟨hm,ha⟩ := hb.payload.external_ok hi (by rw [hd.fields.2.2]; rfl)
    hw.selected (parameters hc hb a).2 hc.plan.resolved hc.plan.structured
    (le_refl 1024)
  obtain ⟨hv,he⟩ := compiled fuel hc hb hw hm ha
  exact ⟨B,cfg,ext,a,hb.planned,hb.mode,hc,hv,he,hw.bounds⟩

theorem available (fuel : Nat) (h : Advertised (.external pin) q)
    (hd : q.Denotes (.external pin) gi)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (hn : Payload.Space gi.cfg.numInstances)
    (hs : Payload.Sites gi.vk b cs) :
    ∃ B cfg ext a, Available fuel q pin gi b cs (Decider.probe (P := pairingC) gi).isNone
        B cfg ext a := by
  cases ht : Decider.probe (P := pairingC) gi with
  | none => exact fallback fuel h hd hi hn hs
  | some job => exact positive fuel h hd hi hn hs ht

theorem planned (fuel : Nat) (h : Advertised (.external pin) q)
    (hd : q.Denotes (.external pin) gi) (hu : Rotation.Fits q.key q.instances) :
    ∃ b cs B cfg ext a, Available fuel q pin gi b cs (Decider.probe (P := pairingC) gi).isNone
        B cfg ext a := by
  obtain ⟨b,cs,hi,hn,hs⟩ := Rotation.wide h hd hu
  exact ⟨b,cs,available fuel h hd hi hn hs⟩

theorem inline_verified (h : Assembly q .qvm gi b cs cfg B)
    (hr : Relative.Routed gi b cs B) :
    Solidity.verifiedArithmetic gi B.reads B.pieces B.base = true := by
  obtain ⟨_,_,_,_,a,_,_⟩ := hr.payload
  rw [hr.mode]
  exact hr.payload.inline_ok h.frame.initial (by rw [h.denotes.fields.2.2]; rfl)
    (by rw [h.denotes.fields.2.2]; rfl) (parameters h hr a).1
    h.plan.resolved h.plan.structured (le_refl 1024)

theorem inline_evaluate (fuel : Nat) (h : Assembly q .qvm gi b cs cfg B)
    (hr : Relative.Routed gi b cs B) :
    Decider.evaluate fuel gi B .literal = true := by
  have hc := linked h.planned h.denotes h.plan (Decider.selected (literal B).1)
  simp only [Decider.evaluate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hc,inline_verified h hr⟩

end External

#assert_axioms External.fallback [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.available [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.planned [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.inline_verified [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.inline_evaluate [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
