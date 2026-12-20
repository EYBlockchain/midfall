import Midfall.Compiler.Coverage.Legacy.Layout

/-! The compatibility probe ensures that the original QVM plan already satisfies the checked source layout. -/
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


open Qvm.Emit.Check (start offset metadata)
open Flow (Origin)
namespace LayoutInfo

variable (layout : LayoutInfo s₀ n l cfg)
include layout

theorem origin (hr : Decider.Reusable l) :
    Origin ⟨s₀,abiVerifyProofProofCptr,needed s₀,n,l.vk.len⟩ l cfg := by
  refine ⟨layout.metadata,layout.proof,?_,rfl⟩
  exact (Spill.retained hr.2.2.2.1).symm.trans (congrArg Spill.adjust layout.memory)

theorem reserve (hr : Decider.Reusable l) : Payload.Reserve cfg := by
  have hu := hr.2.2.1
  have ht : l.memory.quotientStackHi = l.memory.quotientStackMptr +
      max (cfg.quotientStackWords * 32) 192 := by
    rw [layout.memory]
    kernel_rfl
  have hm := (layout.origin hr).scratch.stack
  unfold Flow.stackBase alignUp at hm
  refine ⟨?_,?_,layout.terms,layout.limited⟩ <;> omega

theorem real :
    l.data = Allocation.result s₀ l.vk l.memory := by
  rw [layout.assigned,layout.memory]
  exact Layout.raw_eq ..

theorem sorted (hr : Decider.Reusable l) :
    l.sortedSimple = sortedNats s₀.selectors := by
  rw [hr.2.2.2.2,layout.metadata]
  rfl

end LayoutInfo

theorem assembly (hi : Initial gi.vk gi.cfg.numInstances b cs)
    (hs : Sites gi.vk b cs)
    (hk : Vk.Shape (buildInputsOf gi (schedule gi.vk b cs).metadata) o.out.plan.vk)
    (hr : Decider.Reusable o.out.plan)
    (hw : LayoutInfo (schedule gi.vk b cs) gi.cfg.numInstances o.out.plan cfg) :
    Realized gi b cs cfg o ∧ Relative.Frame gi b cs cfg o := by
  have hc : Realized gi b cs cfg o := ⟨hw.origin hr,hw.reserve hr,hk,hr.2.1⟩
  obtain ⟨hf,hp,hl⟩ := counts hi hk
  exact ⟨hc,⟨hi,(Pcs.needed_bound _).trans hi.fits.traces,
    hr.2.1.trans (by decide),hw.origin hr,hw.real,hw.sorted hr,hc.native hi hs,hl⟩,hf,hp⟩

end Legacy


#assert_axioms Legacy.LayoutInfo.origin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.LayoutInfo.reserve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.LayoutInfo.real [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.LayoutInfo.sorted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.assembly [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
