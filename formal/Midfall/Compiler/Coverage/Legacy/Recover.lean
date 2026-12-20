import Midfall.Compiler.Coverage.Legacy.Bounds

/-! A legacy build that passed the structural probe yields the same layout facts as the fallback planner. -/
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


theorem lower (h : Advertised t q) (hd : q.Denotes t gi)
    (hi : Initial gi.vk gi.cfg.numInstances b cs)
    (hg : Generates (P := pairingC) gi o) :
    let s := schedule gi.vk b cs
    generateVk (P := pairingC) Features.solidity (vkBuildEnvOf (frFieldCtx gi.E.delta) gi.vk.cs)
      gi.codecs (buildInputsOf gi s.metadata) = .ok o.out.plan.vk ∧
    newFromVk Features.solidity (frFieldCtx gi.E.delta) gi.vk.cs s.metadata
      gi.cfg.numInstances gi.cfg.accumulator o.out.plan.vk = .ok o.out.plan := by
  obtain ⟨raw,w,hm,hv,_,ha⟩ := generate_spec hg
  have hk : o.out.plan.vk = w := plan_vk_of_generateAll ha
  have hc := (Payload.widened h hd).single
  rw [hc] at hm
  obtain rfl := Except.ok.inj (hi.meta.symm.trans hm)
  refine ⟨by rw [hk]; exact hv,?_⟩
  unfold generateAll at ha
  obtain ⟨m,hm₁,ha₁⟩ := Runs.bind.mp ha
  rw [hc] at hm₁
  obtain rfl := Except.ok.inj (hi.meta.symm.trans hm₁)
  obtain ⟨l,hl,ha₂⟩ := Runs.bind.mp ha₁
  obtain ⟨_,_,ha₃⟩ := Runs.bind.mp ha₂
  obtain ⟨_,_,ha₄⟩ := Runs.bind.mp ha₃
  rw [hk]
  split at ha₄
  · have hp : l = o.out.plan := congrArg GenOut.plan (Except.ok.inj ha₄)
    rw [← hp]
    exact hl
  · cases ha₄

theorem recover (h : Advertised t q) (hd : q.Denotes t gi)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (hs : Sites gi.vk b cs)
    (hg : Generates (P := pairingC) gi o) (hr : Decider.Reusable o.out.plan) :
    ∃ cfg, Realized gi b cs cfg o ∧ Relative.Frame gi b cs cfg o ∧
      LayoutInfo (schedule gi.vk b cs) gi.cfg.numInstances o.out.plan cfg := by
  obtain ⟨hv,hl⟩ := lower h hd hi hg
  have hk := key h hd hv hr.1
  obtain ⟨hf,hp,_⟩ := counts hi hk
  obtain ⟨cfg,hw⟩ := from_key hi hf hp (Qvm.Artifact.wide h hd) hl
  obtain ⟨ha,hb⟩ := assembly (o := o) hi hs hk hr hw
  exact ⟨cfg,ha,hb,hw⟩

theorem plan (h : Advertised (.external pin) q) (hd : q.Denotes (.external pin) gi)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (hn : Payload.Space gi.cfg.numInstances)
    (hs : Sites gi.vk b cs) (hg : Generates (P := pairingC) gi o)
    (hr : Decider.Reusable o.out.plan) :
    ∃ B cfg, Decider.plan (P := pairingC) gi .qvm false = some B ∧ B.base = .qvm o ∧
      Assembly q (.external pin) gi b cs cfg B ∧
      LayoutInfo (schedule gi.vk b cs) gi.cfg.numInstances B.base.output.out.plan cfg := by
  obtain ⟨cfg,hk,hf,hw⟩ := recover h hd hi hs hg hr
  have hl : Decider.lower (P := pairingC) gi .qvm false = some (.qvm o) := by
    change (Generator.Certified.generate (P := pairingC) gi).toOption.map Solidity.Artifact.qvm = _
    rw [show Generator.Certified.generate (P := pairingC) gi = .ok o from hg]; rfl
  obtain ⟨B,hb,hbase⟩ := hf.toAssembler.assemble (ar := .qvm o)
  have ha := Decider.accepted_ok (h.accepted hd).1
  have hp := hk.fits (Payload.widened h hd) ha hi hn hs (Decider.lowered hl).2
  have he : Decider.plan (P := pairingC) gi .qvm false = some B :=
    Option.bind_eq_some_iff.mpr ⟨_,hl,Option.bind_eq_some_iff.mpr
      ⟨_,hb,by rw [hp]; rfl⟩⟩
  refine ⟨B,cfg,he,hbase,⟨hd,ha,Decider.planned he,?_,?_⟩,?_⟩ <;> rw [hbase]
  · exact hk
  · exact hf
  · exact hw

end Legacy


#assert_axioms Legacy.lower [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.recover [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.plan [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
