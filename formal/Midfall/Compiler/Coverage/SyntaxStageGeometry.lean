import Midfall.Compiler.Coverage.SyntaxInspected
import Midfall.Compiler.Coverage.SyntaxWeightsWhole
import Midfall.Compiler.Coverage.Flow.AccessPinned
import Midfall.Compiler.Coverage.Flow.AccessGuards
import Midfall.Compiler.Coverage.Flow.AccessPreserves
import Midfall.Compiler.Coverage.Flow.PcsSimTotal
import Midfall.Compiler.Coverage.Vm.CarryPermissions

/-! Recover release syntax and point bounds from a common placement and PCS receipt. -/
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

def staging (q : DeciderRequest.Input) (gi : DeciderRequest.Model)
    (b : Nat) (cs : Array Nat) (B : Bundle) :=
  Flow.site q b cs (Pcs.needed (schedule gi.vk b cs)) B

theorem Assembly.filePlan (h : Assembly q t gi b cs cfg B) (hp : PcsReceipt gi B out bs) :
    FilePlan gi B.base (staging q gi b cs B) cfg := by
  have hh := h.planned
  refine ⟨h.accepted,h.published,Flow.built h.plan.lowered,hh.origin,
    Syntax.small hh.initial hh.points h.realized.short,h.realized.reserve.syntax_ok,
    by rw [h.denotes.fields.2.1]; rfl,?_,hp.pcs,hp.regions⟩
  rw [h.denotes.fields.1]
  exact hh.initial.key.bound.1

theorem Assembly.pointShape (h : Assembly q t gi b cs cfg B) :
    PointCheck.Shape (renderOf gi B.base.output).pv := by
  rw [← PointCheck.check_iff]
  have hp := h.planned
  have ht := hp.taken h.denotes h.plan
  exact Flow.Site.pointCheck hp.fit rfl ht.offsets hp.origin.addresses.vk h.frame.toAssembler.minimum

#assert_axioms Assembly.filePlan [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.pointShape [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
