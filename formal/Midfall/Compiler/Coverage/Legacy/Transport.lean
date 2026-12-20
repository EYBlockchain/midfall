import Midfall.Compiler.Coverage.Legacy.Sample
import Midfall.Compiler.Coverage.External.Independence

/-! Transport the exact checked arithmetic through a change of pin. Reconstruct evaluator bounds from the original memory plan. -/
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
variable {old : Bundle}

theorem Sample.independent (hs : Sample (probeInput gi) old ext a)
    (hp : Decider.Plan gi .qvm B) (hb : B.base.output = changePin old.base.output pin) :
    B.base.output.out.model.quotientExternal = some ext ∧
    B.base.output.out.plan.quotient = some a ∧
    Evaluator.check 1024 gi.vk B.base.output B.reads B.pieces ext
      (renderWith B.base.output ext a) = true := by
  have hr := hp.resolved
  rw [hb] at hr
  have he : B.reads = old.reads := Option.some.inj (hr.symm.trans hs.pieces.resolved)
  have ht := hp.structured
  rw [he] at ht
  have ho : B.pieces = old.pieces := Except.ok.inj (ht.symm.trans hs.pieces.structured)
  rw [hb]
  refine ⟨hs.external,hs.selected,?_⟩
  rw [he,ho,← External.same_check,← External.pin_independent,erase,
    External.same_check,External.pin_independent]
  exact hs.checked

open Qvm.Artifact (wrapper)
theorem frame {r t : Nat} (hp : l.vkMptr = Layout.atOffset r)
    (he : l.memory.reversedEvalsMptr = Layout.atOffset t) :
    l.quotientExternalFrame = .ok (wrapper l) := by
  rw [LoweringPlan.quotientExternalFrame,quotientExternalFrame,wrapper,hp,he]
  show (do
    let b ← (Layout.atOffset r).value.asUsize
    let e ← (Layout.atOffset t).value.asUsize
    pure (quotientExternalFrameFromBounds b l.vk.len e l.meta_.numEvals
      l.sortedSimple.length)) = _
  rw [Layout.as_size,Layout.as_size,Flow.pn_offset,Flow.pn_offset]
  rfl

theorem limits (h : Assembly q (.external pin) gi b cs cfg B)
    (hl : LayoutInfo (schedule gi.vk b cs) gi.cfg.numInstances B.base.output.out.plan cfg)
    (he : B.base.output.out.model.quotientExternal = some ext) :
    External.Bounds (External.here q gi b cs B) B.base.output.out.plan ext := by
  have hw := frame hl.pointer h.planned.origin.addresses.reversedEvals
  obtain ⟨r,hr,hm⟩ := (Syntax.assembly (Flow.built h.plan.lowered)).rendering
  have hf := Flow.external_frame hr (hm.external.symm.trans he)
  refine External.bounds h.planned.origin ?_ (Except.ok.inj (hf.symm.trans hw))
  rw [hl.pointer,Qvm.Emit.Check.start,Qvm.Emit.Check.offset,Flow.pn_offset]
  unfold External.here
  generalize hx : needed (schedule gi.vk b cs) = k
  rw [h.denotes.fields.1,h.denotes.fields.2.1]
  rfl

end Legacy


#assert_axioms Legacy.Sample.independent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.limits [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
