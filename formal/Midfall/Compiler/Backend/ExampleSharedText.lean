import Midfall.Compiler.Backend.ExampleShell

/-!
Comparing character lists preserves every whitespace and punctuation
choice in the portions of the rendering shared between modes.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance sameModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance sameModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000


structure Unchanged (c : PartialCtx) : Prop where
  deploy : (Text.constructorChars c).val = (Text.constructorChars qCtx).val
  helper : (Text.helperChars c).val = (Text.helperChars qCtx).val
  accumulator : (Text.accChars c).val = (Text.accChars qCtx).val
  load : (Text.loadChars c).val = (Text.loadChars qCtx).val
  transcript : (Text.transcriptChars c).val = (Text.transcriptChars qCtx).val
  old : (Text.lagChars c).val = (Text.lagChars qCtx).val
  new : (Text.lagPatch c).val = (Text.lagPatch qCtx).val
  pcs : (Text.pcsChars c pcsRows).val = (Text.pcsChars qCtx pcsRows).val
  pair : (Text.pairChars c).val = (Text.pairChars qCtx).val
  trace : (Text.returnChars c).val = (Text.returnChars qCtx).val

theorem unchanged_q : Unchanged qCtx := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

open Lean Meta Elab Tactic in
theorem unchanged_d : Unchanged dCtx := by
  constructor
  all_goals
    run_tac do
      let g ← getMainGoal
      let some (_,_,rhs) := (← g.getType).eq? | throwError "equality expected"
      g.assign (← mkEqRefl rhs)

#assert_axioms unchanged_d [propext, Classical.choice, Quot.sound] native []


def updated (o : CertOut) (p : VerifierParts) (check guards : String) (m : Edition) : VerifierParts :=
  { p with
    vkLoading := if m = .stamped then (check ++ "\n") ++ p.vkLoading else p.vkLoading
    lagrange := if m = .base then unbumped o.out.model.numInstances p.lagrange else
      Weights.repairFor o.out.model.numInstances o.out.model.numNegLagranges p.lagrange ++ guards ++ "\n" }

structure Ready (o : CertOut) (cs num : Chars) : Prop where
  nonempty : 0 < o.out.model.numInstances
  simple : Text.Simple (partialCtxOfVerifier o.out.model)
  retained : Unchanged (partialCtxOfVerifier o.out.model)
  constants : (partsOf o.out.model).constants.toList = '\n' :: cs
  smoke : light ++ (partsOf o.out.model).precompileSmoke.toList = smokeText
  notice : verifierNoticeSection (rootCtxOfVerifier o.out.model) = Text.notice
  direct : verifierDirectSection (rootCtxOfVerifier o.out.model) = ""
  rows : o.out.model.pcsComputations = pcsRows.map (List.map String.ofList)
  quotient : light ++ (partsOf o.out.model).quotientAndLinearization.toList = num

theorem vk_updated {ctx : PartialCtx} (h : Text.Simple ctx) (k : Unchanged ctx)
    {check : String} (hp : (check ++ "\n").toList = '\n' :: preflightText) (m : Edition) :
    (if m = .stamped then check ++ "\n" ++ renderVkLoading ctx
      else renderVkLoading ctx).toList = '\n' :: vkStage m := by
  have hv : (renderVkLoading ctx).toList = '\n' :: vkLoadText :=
    (congrArg (fun c => (renderVkLoading c).toList) h.reduced.symm).trans
      ((Text.loadChars ctx).property.trans (k.load.trans vk_newline))
  simp only [vkStage]
  split
  · rw [String.toList_append,hp,hv,List.cons_append]
    rfl
  · exact hv

theorem lag_updated {ctx : PartialCtx} (h : Text.Simple ctx) (k : Unchanged ctx)
    {guards : String} (hg : (guards ++ "\n").toList = '\n' :: gatesText) (m : Edition) :
    light ++ (if m = .base then renderLagrange ctx
      else Weights.repair (renderLagrange ctx) ++ guards ++ "\n").toList = lagStage m := by
  unfold lagStage
  split
  · rw [← h.reduced,(Text.lagChars ctx).property,k.old]
    rfl
  · rw [String.append_assoc,String.toList_append,hg,←h.reduced,
      (Text.lagPatch ctx).property,k.new,←List.append_assoc]
    rfl


theorem Ready.rendered {o : CertOut} {cs num : Chars} (h : Ready o cs num)
    {check guards : String} (hp : (check ++ "\n").toList = '\n' :: preflightText)
    (hg : (guards ++ "\n").toList = '\n' :: gatesText) (m : Edition) :
    Rendered (rootCtxOfVerifier o.out.model) (updated o (partsOf o.out.model) check guards m)
      cs num m := by
  let c := partialCtxOfVerifier o.out.model
  have k : Unchanged c := h.retained
  have s : Text.Simple c := h.simple
  refine ⟨h.constants,h.smoke,?_,h.notice,?_,?_,?_,vk_updated s k hp m,?_,
    ?_,h.quotient,?_,?_⟩
  · change light ++ (renderConstructors c).toList = _
    rw [←s.reduced,(Text.constructorChars c).property,k.deploy]
    rfl
  · change light ++ (renderAssemblyHelpers c).toList = _
    rw [←s.reduced,(Text.helperChars c).property,k.helper]
    rfl
  · change light ++ (renderAccumulatorHelpers c).toList = _
    rw [←s.reduced,(Text.accChars c).property,k.accumulator]
    rfl
  · change light ++ (renderTraceAndGasHelpers c).toList ++
        (verifierDirectSection (rootCtxOfVerifier o.out.model)).toList ++
        vhAfterTraceAndGas.toList = localsText
    rw [←s.reduced,Text.trace_disabled,h.direct,fixedLocals.property,String.toList_empty,
      List.append_nil,List.append_nil]
    rfl
  · change light ++ (renderTranscriptProofParser c).toList = _
    rw [←s.reduced,(Text.transcriptChars c).property,k.transcript]
    rfl
  · dsimp only [updated]
    rw [Weights.repairFor_pos h.nonempty,unbumped_pos h.nonempty]
    exact lag_updated s k hg m
  · change light ++ (renderPcs c o.out.model.pcsComputations).toList = _
    rw [←s.reduced,h.rows,(Text.pcsChars c pcsRows).property,k.pcs]
    rfl
  · change light ++ (renderFinalPairing c).toList ++ ('\n' :: light) ++
      (renderTraceReturn c).toList ++ vhFooter.toList = _
    rw [←s.reduced,(Text.pairChars c).property,(Text.returnChars c).property,k.pair,k.trace]
    delta vhFooter
    simp only [Text.literalChars]
    rfl

#assert_axioms Ready.rendered [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
