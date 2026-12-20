import Midfall.Compiler.Coverage.Legacy.Transport

/-! Recover a pinned final plan, all external arithmetic checks and memory bounds after a positive probe. -/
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

namespace Legacy

open Midfall.Generator.PlanNew
open Midfall.Generator.QuotientFold
open Solidity (Artifact Bundle)
open Payload (Realized Sites Ground)
open Pcs (needed)
variable {b k : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig}
  {B : Bundle} {l : Vm.Plan} {w : Halo2VerifyingKey} {o : CertOut}
  {ext : QuotientExternal} {pin : Evaluator.Pin} {a : PlannedQuotient}
  {m : Model} {z : Flow.Site} {s₀ : Streams}
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

open Evaluator (renderWith)
open Decider (probeInput)

theorem resume (fuel : Nat) {old : Bundle}
    (hs : Sample (probeInput gi) old ext a)
    (h : Assembly q (.external pin) gi b cs cfg B)
    (hb : B.base.output = changePin old.base.output pin)
    (hl : LayoutInfo (schedule gi.vk b cs) gi.cfg.numInstances B.base.output.out.plan cfg) :
    let v := Decider.Variant.pinned ext pin (renderWith B.base.output ext a)
    Decider.select B (.external pin) = some v ∧
    Decider.evaluate fuel gi B v = true ∧
    External.Bounds (External.here q gi b cs B) B.base.output.out.plan ext := by
  obtain ⟨he,ha,hp⟩ := hs.independent h.plan hb
  have hu := limits h hl he
  have hs := External.choose (B := B) he ha pin
  have hc := External.linked h.planned h.denotes h.plan (Decider.selected hs)
  have hcall := External.caller_checked hc he rfl h.plan.constants
  have hm := External.placed hc h.plan.slots hu h.planned.origin h.sorted
  refine ⟨hs,?_,hu⟩
  simp only [Decider.evaluate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hc,⟨hp,hcall⟩,hm⟩

theorem active (fuel : Nat)
    (h : Advertised (.external pin) q) (hd : q.Denotes (.external pin) gi)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (hn : Payload.Space gi.cfg.numInstances)
    (hs : Sites gi.vk b cs) {old : Bundle} (hr : Sample (probeInput gi) old ext a) :
    ∃ B cfg,
      Decider.plan (P := pairingC) gi .qvm false = some B ∧
      B.base = .qvm B.base.output ∧ Assembly q (.external pin) gi b cs cfg B ∧
      (let v := Decider.Variant.pinned ext pin (renderWith B.base.output ext a)
       Decider.select B (.external pin) = some v ∧
       Decider.evaluate fuel gi B v = true ∧
       External.Bounds (External.here q gi b cs B) B.base.output.out.plan ext) := by
  obtain ⟨B,cfg,hp,hb,ha,hl⟩ := plan h hd hi hn hs (reprobe hd hr.output) hr.fits
  have he : B.base.output = changePin old.base.output pin := congrArg Artifact.output hb
  exact ⟨B,cfg,hp,by rw [he]; exact hb,ha,resume fuel hr ha he hl⟩

end Legacy


#assert_axioms Legacy.resume [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.active [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
