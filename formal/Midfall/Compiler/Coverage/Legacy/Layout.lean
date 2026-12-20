import Midfall.Compiler.Coverage.Legacy.Key

/-! Recover the original compiler's pointer, proof schedule, PCS sizing and exact layout configuration. -/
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


open Qvm.Emit.Check (actual start offset proofAt offsets metadata)
open Midfall.Generator.QuotientFoldCompute

/-- Reconstruction up to all plan fields that the non-arithmetic passes read.
The original QVM planner is still responsible for its compressed program. -/
structure LayoutInfo (s : Streams) (n : Nat) (l : Vm.Plan)
    (cfg : VerifierMemoryLayoutConfig) : Prop where
  pointer : l.vkMptr = start s n
  metadata : l.meta_ = Qvm.Emit.Check.metadata s
  proof : l.proofLayout = proofAt s
  assigned : l.data = actual s n l.vk
  memory : l.memory = Layout.allocated s n (needed s) l.vk (offset s n) cfg
  limited : Pcs.Limited cfg.pcs
  terms : cfg.accMsmTerms < 2^96

theorem size (hi : Initial vk n b cs)
    (hf : w.fixedComms.length = (schedule vk b cs).fixed)
    (hp : w.permutationComms.length = (schedule vk b cs).columns.length) :
    let s := schedule vk b cs
    ∃ pcs, memoryRequirements (metadata s) (actual s n w) = .ok pcs ∧
      Pcs.Limited pcs := by
  let s := schedule vk b cs
  have ha : Pcs.Available s (actual s n w) :=
    (Pcs.form hi).available hf hp n 0 (offset s n) verifierMemoryLayoutConfigDefault
  obtain ⟨_,_,hz⟩ := Pcs.sizing hi ha rfl
  exact ⟨_,hz.memory⟩

theorem from_key (hi : Initial gi.vk gi.cfg.numInstances b cs)
    (hf : w.fixedComms.length = (schedule gi.vk b cs).fixed)
    (hp : w.permutationComms.length = (schedule gi.vk b cs).columns.length)
    (hs : Qvm.Artifact.Settings gi)
    (he : newFromVk Features.solidity (frFieldCtx gi.E.delta) gi.vk.cs
      (schedule gi.vk b cs).metadata gi.cfg.numInstances gi.cfg.accumulator w = .ok l) :
    ∃ cfg, LayoutInfo (schedule gi.vk b cs) gi.cfg.numInstances l cfg := by
  let s := schedule gi.vk b cs
  let env := envOf (frFieldCtx gi.E.delta) gi.vk.cs
  have hr := (Pcs.reservation (env := env) hi rfl hf hp).1
  obtain ⟨pcs,hpcs,hl⟩ := size hi hf hp
  unfold newFromVk at he
  obtain ⟨p,hp0,he⟩ := Runs.bind.mp he
  obtain rfl := Except.ok.inj (hr.symm.trans hp0)
  obtain ⟨a,ha,he⟩ := Runs.bind.mp he
  obtain rfl := Except.ok.inj ((offsets s).symm.trans ha)
  obtain ⟨qplan,_,he⟩ := Runs.bind.mp he
  obtain ⟨build,_,he⟩ := Runs.bind.mp he
  obtain ⟨u,_,he⟩ := Runs.bind.mp he
  obtain ⟨pcs',hp',he⟩ := Runs.bind.mp he
  obtain rfl := Except.ok.inj (hpcs.symm.trans hp')
  obtain ⟨terms,ht,he⟩ := Runs.bind.mp he
  obtain rfl := Except.ok.inj (hs.terms.symm.trans ht)
  let cfg := {verifierMemoryLayoutConfigDefault with
    quotientStateWords := quotientStateWords qplan.selectorFold
    quotientStackWords := quotientStackWordsForBuild build u
    accMsmTerms := (if gi.cfg.accumulator.isSome then 1 else 0)
    pcs := pcs}
  have hm := Layout.memory (env := env) s gi.cfg.numInstances (needed s)
    (offset s gi.cfg.numInstances) w cfg rfl
  obtain ⟨mem,hm',he⟩ := Runs.bind.mp he
  obtain rfl := Except.ok.inj (hm.symm.trans hm')
  obtain ⟨model,_,he⟩ := Runs.bind.mp he
  obtain ⟨⟨prog,ptr,slots⟩,_,he⟩ := Runs.bind.mp he
  dsimp only at he
  split at he <;> try contradiction
  obtain ⟨_,_,he⟩ := Runs.bind.mp he
  split at he <;> try contradiction
  split at he <;> try contradiction
  cases he
  refine ⟨cfg,rfl,rfl,rfl,rfl,rfl,hl,?_⟩
  change (if gi.cfg.accumulator.isSome then 1 else 0 : Nat) < 2^96
  split <;> decide

end Legacy


#assert_axioms Legacy.size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.from_key [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
