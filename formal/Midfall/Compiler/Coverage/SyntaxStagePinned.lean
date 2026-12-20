import Midfall.Compiler.Coverage.SyntaxStageInline
import Midfall.Compiler.Coverage.External.Available

/-! Pin-aware caller rendering, linkage and memory analysis on both release paths. -/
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


open Midfall.Generator.QuotientFold
variable {ext : QuotientExternal} {pin : Evaluator.Pin} {a : PlannedQuotient}
  {src : Bytes} {rel : Bool}

theorem Assembly.callerSupply (h : Assembly q (.external pin) gi b cs cfg B) :
    Syntax.Typing.Supply Syntax.Typing.callerNames (Syntax.header gi B.base).constants := by
  have hr := h.published.printable
  have hp : gi.flags.expectedQuotient = some pin := h.modePin
  unfold Syntax.header Syntax.Assembly.parsed
  rw [hp] at hr ⊢
  exact Syntax.Typing.caller_supply hr (Syntax.Typing.artifact _)

theorem Assembly.pinnedEmitted (h : Assembly q (.external pin) gi b cs cfg B)
    (hp : PcsReceipt gi B out bs)
    (hm : B.base = .qvm B.base.output)
    (hb : Coverage.External.Bounds (Coverage.External.here q gi b cs B) B.base.output.out.plan ext)
    (hs : Decider.Selected B (.external pin) (.pinned ext pin src)) :
    Emitted gi B (.pinned ext pin src) := by
  have hc := Coverage.External.linked h.planned h.denotes h.plan hs
  have hl := h.filePlan hp
  have hw := Coverage.External.ports hb h.planned.origin h.sorted h.simple h.planned.edge_cap
  have he : B.base.output.out.model.quotientExternal = some ext := by
    cases hs with | external he _ _ => exact he
  refine ⟨?_,h.modePin.symm,hl.pinned_code hc he,power_external _ _ _ _,
    fun hr => h.externalAllowed hb hr⟩
  apply hl.fields _ (fun _ => h.pointShape) (fun _ => h.printGuards)
  have ht : gi.flags.expectedQuotient = some pin := h.modePin
  rw [ht]
  exact Printed.pinned he (h.qvmSource hm) hc.2.1
    (congrArg List.length (Syntax.assembly (Flow.built h.plan.lowered)).simple)
    hw h.callerSupply

theorem External.Available.emitted
    (ha : Available fuel q pin gi b cs rel B cfg ext a)
    (hp : PcsReceipt gi B out bs) :
    Emitted gi B (.pinned ext pin (Evaluator.renderWith B.base.output ext a)) :=
  ha.assembly.pinnedEmitted hp ha.mode ha.bounds (Decider.selected ha.select)

#assert_axioms Assembly.callerSupply [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.pinnedEmitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.Available.emitted [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
