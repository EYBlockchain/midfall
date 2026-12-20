import Midfall.Compiler.Coverage.SyntaxStageInspect

/-! Recover unpinned QVM source and the actual permission witness from the arithmetic plan. -/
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


theorem Assembly.modePin (h : Assembly q t gi b cs cfg B) :
    gi.flags.expectedQuotient = t.pin := by rw [h.denotes.fields.2.2]; rfl

theorem Assembly.modeExternal (h : Assembly q t gi b cs cfg B) :
    gi.flags.externalQuotient = t.pin.isSome := by rw [h.denotes.fields.2.2]; rfl

theorem Assembly.unpinned (h : Assembly q t gi b cs cfg B) (ht : t.pin = none) :
    B.base.output.out.model.quotientExternal = none := by
  have he := Coverage.External.is_external (Flow.built h.plan.lowered)
  rw [h.modeExternal,ht] at he
  cases hx : B.base.output.out.model.quotientExternal with
  | none => rfl
  | some _ => rw [hx] at he; contradiction

theorem Assembly.qvmSource (h : Assembly q t gi b cs cfg B) (hm : B.base = .qvm B.base.output) :
    B.base.output.out.model.quotientDirect = none := by
  have hl : Decider.Lowered gi (.qvm B.base.output) := hm ▸ h.plan.lowered
  have ha := Syntax.assembled h.plan.lowered
  cases hl with
  | qvm hg =>
    cases he : gi.flags.externalQuotient with
    | true =>
      obtain ⟨_,_,hr⟩ := Syntax.Assembly.external ha he
      exact hr.direct
    | false =>
      obtain ⟨_,_,hr⟩ := Syntax.Assembly.compact ha he (Syntax.no_direct hg)
      exact hr.direct

def PlainText (gi : DeciderRequest.Model) (B : Bundle) :=
  Printed (partialCtxOfVerifier B.base.output.out.model)
    (Syntax.header gi B.base).constants gi.flags.expectedQuotient (Solidity.numerator B.base)

theorem Assembly.plainText (h : Assembly q t gi b cs cfg B) (hp : PcsReceipt gi B out bs)
    (ht : PlainText gi B) : CheckedText gi B .literal :=
  (h.filePlan hp).fields ht (fun _ => h.pointShape) (fun _ => h.printGuards)

theorem Assembly.inlineText (h : Assembly q .qvm gi b cs cfg B)
    (hp : PcsReceipt gi B out bs) (hr : Relative.Routed gi b cs B) :
    PlainText gi B ∧ PowerCheck B.base .literal := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hu,_⟩ := hr.payload
  have hc := (Coverage.External.surface h hr hu.selected.quotient).2 h.modeExternal
  have hx : Solidity.numerator B.base =
      Solidity.vmNumerator (partialCtxOfVerifier B.base.output.out.model) := by
    exact congrArg Solidity.numerator hr.mode
  constructor
  · unfold PlainText
    rw [hx,h.modePin]
    exact Printed.qvm (h.unpinned rfl) (h.qvmSource hr.mode) hc (h.filePlan hp).support
  · rw [hr.mode]
    exact power_qvm hc

theorem Assembly.inlineEmitted (h : Assembly q .qvm gi b cs cfg B)
    (hp : PcsReceipt gi B out bs) (hr : Relative.Routed gi b cs B) :
    Emitted gi B .literal := by
  obtain ⟨ht,hw⟩ := h.inlineText hp hr
  exact ⟨h.plainText hp ht,h.modePin.symm,literal_code gi B,hw,
    fun _ => h.inlineAllowed hr h.modeExternal hw⟩

#assert_axioms Assembly.modePin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.modeExternal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.unpinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.qvmSource [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.plainText [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.inlineText [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.inlineEmitted [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
