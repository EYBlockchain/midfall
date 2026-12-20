import Midfall.Compiler.Coverage.SyntaxStageVariant
import Midfall.Compiler.Coverage.Vm.DirectLiteral
import Midfall.Compiler.Coverage.Vm.DirectPermissions
import Midfall.Compiler.Coverage.Vm.PermissionBound

/-! Instantiate memory analysis for each of the four code-generation choices. -/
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
variable {o : Direct.Product} {family : Source.Body} {d : Direct.Build}
  {g : Optimized.Emit.Generated} {ext : QuotientExternal} {pin : Evaluator.Pin}
  {src : Bytes}

theorem Assembly.inlineAllowed (h : Assembly q t gi b cs cfg B)
    (hr : Relative.Routed gi b cs B) (he : gi.flags.externalQuotient = false)
    (hp : PowerCheck B.base .literal) : AllowedNumerator B .literal whole := by
  have hj : B.base.extra = [] := by rw [hr.mode]; rfl
  have h1 := h.plan.constants.1
  rw [hj,List.append_nil] at h1
  have hc : Interpret.Constants B.base.output.out.plan (constTableOf B.base.output.out.model) :=
    Interpret.Constants.of_expected rfl h1
  have hh : Decider.powerCheck (.qvm B.base.output) whole = true := by
    have := hp whole
    rw [hr.mode] at this
    exact this
  intro xs heap ha _
  rw [selected,hr.mode]
  exact hr.payload.permissions_bounded h.frame.initial h.accepted.shape.production.1 he hc
    h.plan.resolved h.plan.structured ha.2 ha.1.1 hh

theorem Assembly.externalAllowed (h : Assembly q (.external pin) gi b cs cfg B)
    (hb : Coverage.External.Bounds (Coverage.External.here q gi b cs B) B.base.output.out.plan ext)
    (hr : Ready (image B) B whole) : AllowedNumerator B (.pinned ext pin src) whole := by
  intro xs heap _ hp
  apply Runs.weaken (h.callerAccess hb hr.fails (hp rfl) heap) _ (by decide)
  rintro _ _ rfl
  rfl

theorem Assembly.literalAllowed (h : Assembly q t gi b cs cfg B)
    (hm : B.base = .direct o family)
    (hi : Writes.Image B.base.output.out.plan B.reads o.build)
    (hs : Direct.Structured.Supported o.build B.reads B.pieces)
    (ho : OptimizerInput o.build family)
    (he : family = (Callback.weighted o.build.layout B.pieces.terms.toList).map Direct.Write.emit) :
    AllowedNumerator B .literal whole := by
  intro xs heap _ _
  rw [selected,hm]
  exact Permission.DirectPass.literal_closed (o := o) hi hs ho h.writes_suitable he h.vk_floor

theorem Assembly.optimizedAllowed (h : Assembly q t gi b cs cfg B)
    (hi : Writes.Image B.base.output.out.plan B.reads d)
    (hs : Direct.Structured.Supported d B.reads B.pieces)
    (ho : OptimizerInput d family)
    (he : family = (Callback.weighted d.layout B.pieces.terms.toList).map Direct.Write.emit)
    (hg : Tuned.Shape d family g) :
    AllowedNumerator B (.optimized d g.body) whole := by
  intro xs heap _ _
  exact Permission.DirectPass.permissions hi hs ho h.writes_suitable he h.vk_floor hg

#assert_axioms Assembly.inlineAllowed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.externalAllowed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.literalAllowed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.optimizedAllowed [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
