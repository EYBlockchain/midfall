import Midfall.Compiler.Coverage.SyntaxStageInline
import Midfall.Compiler.Coverage.Vm.DirectEvaluation

/-! Recover the literal family text and construct both Direct source certificates on one assembly. -/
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

open Direct (Write)
variable {o : Direct.Product} {family : Source.Body} {d : Direct.Build}
  {g : Optimized.Emit.Generated} {opts : Optimized.Options}


theorem Assembly.directRendering (h : Assembly q t gi b cs cfg B)
    (hr : DirectRoute B o family) :
    B.base.output.out.model.quotientDirect = some o.build.render := by
  have hh := (h.direct_lowered hr.base).2.2
  rw [hr.base]
  exact hh.2.2.2.2.1

theorem Assembly.directEvidence (h : Assembly q t gi b cs cfg B)
    (hr : DirectRoute B o family)
    (ht : TypedDirect gi.vk.cs gi.E.delta o.result.out.plan o.build) :
    Syntax.LiteralDirect.Certificate o.build
      (Callback.weighted o.build.layout B.pieces.terms.toList) := by
  have hp := h.plan.resolved
  rw [hr.base] at hp
  have he := ht.text h.frame.initial.key.domain.wf.csDegreeMatches hp h.plan.structured
  have hh := (Permission.DirectPass.all_valid hr.geometry h.writes_suitable).mono
    (show 402 ≤ Syntax.Typing.treeLimit by decide +kernel)
  unfold Writes.Valid Syntax.LiteralDirect.allWrites at hh
  rw [List.forall_mem_append,List.forall_mem_append] at hh
  exact ⟨he,hh.1.1,hh.1.2,hh.2 _ (List.mem_singleton_self _)⟩

theorem Assembly.directText (h : Assembly q t gi b cs cfg B)
    (hp : PcsReceipt gi B out bs) (hr : DirectRoute B o family)
    (ht : TypedDirect gi.vk.cs gi.E.delta o.result.out.plan o.build)
    (hn : t.pin = none) : PlainText gi B := by
  have hw : Solidity.numerator B.base = [.block (Direct.terms o.build
      ((Callback.weighted o.build.layout B.pieces.terms.toList).map Direct.Write.emit))] := by
    rw [hr.base,hr.family]
    rfl
  unfold PlainText
  rw [hw,h.modePin,hn]
  exact Printed.direct (h.unpinned hn) (h.directRendering hr) (h.directEvidence hr ht)
    (h.filePlan hp).support

theorem Assembly.directEmitted (h : Assembly q .direct gi b cs cfg B)
    (hp : PcsReceipt gi B out bs) (hr : DirectRoute B o family)
    (ht : TypedDirect gi.vk.cs gi.E.delta o.result.out.plan o.build) :
    Emitted gi B .literal := by
  have hg := hr.geometry
  exact ⟨h.plainText hp (h.directText hp hr ht rfl),h.modePin.symm,literal_code gi B,
    by rw [hr.base]; exact power_direct _ _,fun _ =>
      h.literalAllowed hr.base hg.image hg.supported hg.bounds hr.family⟩

theorem Assembly.optimizedEmitted (h : Assembly q (.optimized opts) gi b cs cfg B)
    (hp : PcsReceipt gi B out bs) (hr : DirectRoute B o family)
    (hg : Tuned.Shape o.build family g)
    (hs : Syntax.Typing.OptimizedScope o.build g.body) :
    Emitted gi B (.optimized o.build g.body) := by
  have hf := h.filePlan hp
  have hi := hr.geometry
  exact ⟨hf.direct_opt (h.unpinned rfl) (h.directRendering hr) hs h.pointShape h.printGuards,
    h.modePin.symm,hf.optimized_code hs,power_optimized _ _ _,fun _ =>
      h.optimizedAllowed hi.image hi.supported hi.bounds hr.family hg⟩

#assert_axioms Assembly.directRendering [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.directEvidence [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.directText [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.directEmitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.optimizedEmitted [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
