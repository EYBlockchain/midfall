import Midfall.Compiler.Backend.ExampleFile

/-!
Reconstruct the verifier from its sections without resplitting strings.
Whitespace around include directives belongs to the token certificate.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance shellModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance shellModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000


def loadText (p : VerifierParts) :=
  light ++ p.finalPairing.toList ++ ('\n' :: light) ++ p.traceReturn.toList ++ vhFooter.toList

def variableText (r : RootCtx) (p : VerifierParts) :=
  light ++ p.traceAndGasHelpers.toList ++ (verifierDirectSection r).toList ++ vhAfterTraceAndGas.toList

structure Rendered (r : RootCtx) (p : VerifierParts) (cs num : Chars) (m : Edition) : Prop where
  constants : p.constants.toList = '\n' :: cs
  smoke : light ++ p.precompileSmoke.toList = smokeText
  deploy : light ++ p.constructors.toList = constructorText
  notice : verifierNoticeSection r = Text.notice
  helper : light ++ p.assemblyHelpers.toList = helpersText
  accumulator : light ++ p.accumulatorHelpers.toList = accumulatorText
  locals : variableText r p = localsText
  vk : p.vkLoading.toList = '\n' :: vkStage m
  transcript : light ++ p.transcriptProofParser.toList = transcriptText
  lag : light ++ p.lagrange.toList = lagStage m
  quotient : light ++ p.quotientAndLinearization.toList = num
  pcs : light ++ p.pcs.toList = openingText
  tail : loadText p = tailText

theorem glue : includeGlue.toList = '\n' :: light := String.toList_ofList

noncomputable def diagramOf (front notice : Chars) (r : RootCtx) (p : VerifierParts) (cs : Chars) :=
  let start := join (join front cs) (light ++ p.precompileSmoke.toList)
  let main := join (join start (light ++ p.constructors.toList)) notice
  let routines := join (join (join main (light ++ p.assemblyHelpers.toList))
    (light ++ p.accumulatorHelpers.toList)) (variableText r p)
  let read := join (routines ++ p.vkLoading.toList) (light ++ p.transcriptProofParser.toList)
  let numerator := join (join read (light ++ p.lagrange.toList)) (light ++ p.quotientAndLinearization.toList)
  join (join numerator (light ++ p.pcs.toList)) (loadText p)



private theorem spell_aux (front notice : Chars) (r : RootCtx) (p : VerifierParts) (cs : Chars)
    (pre blank banner : String)
    (hd : pre.toList = front)
    (hs : blank.toList = '\n' :: light)
    (hc : p.constants.toList = '\n' :: cs)
    (hn : banner.toList = '\n' :: notice ++ ('\n' :: light)) :
    (pre ++ p.constants ++ blank ++ p.precompileSmoke ++ blank ++ p.constructors ++
      banner ++ p.assemblyHelpers ++ blank ++ p.accumulatorHelpers ++ blank ++
      p.traceAndGasHelpers ++ verifierDirectSection r ++ vhAfterTraceAndGas ++ p.vkLoading ++
      blank ++ p.transcriptProofParser ++ blank ++ p.lagrange ++ blank ++ p.quotientAndLinearization ++
      blank ++ p.pcs ++ blank ++ p.finalPairing ++ blank ++ p.traceReturn ++ vhFooter).toList =
      diagramOf front notice r p cs := by
  simp only [String.toList_append,hd,hs,hc,hn,diagramOf,join,variableText,loadText,
    List.append_assoc,List.cons_append]

private theorem diagram_aux (front notice : Chars) (r : RootCtx) (p : VerifierParts) (cs : Chars)
    (hd : vhPrologue.toList = front)
    (hc : p.constants.toList = '\n' :: cs)
    (hn : (verifierNoticeSection r).toList = '\n' :: notice ++ ('\n' :: light)) :
    (renderHalo2Verifier r p).toList = diagramOf front notice r p cs :=
  spell_aux front notice r p cs _ _ _ hd glue hc hn

noncomputable abbrev diagram := diagramOf lead.val noticeText

theorem diagram_eq {r : RootCtx} {p : VerifierParts} {cs : Chars}
    (hc : p.constants.toList = '\n' :: cs)
    (hn : verifierNoticeSection r = Text.notice) :
    (renderHalo2Verifier r p).toList = diagram r p cs := by
  exact diagram_aux _ _ _ _ _ lead.property hc ((congrArg String.toList hn).trans notice_cut)

theorem Rendered.link {r : RootCtx} {p : VerifierParts} {cs num : Chars} {m : Edition}
    (h : Rendered r p cs num m) :
    (renderHalo2Verifier r p).toList = assemble cs num m := by
  rw [diagram_eq h.constants h.notice]
  simp only [diagram,diagramOf,h.smoke,h.deploy,h.helper,h.accumulator,h.locals,h.vk,h.transcript,h.lag,
    h.quotient,h.pcs,h.tail]
  rfl

theorem Rendered.parse {r : RootCtx} {p : VerifierParts} {cs num : Chars} {m : Edition}
    {z : Specific} (h : Rendered r p cs num m)
    (scope : Source.wellScoped (z.verifier m) = true) (start : Entry z.head cs)
    (numerator : Segment num (numWords z)) :
    Source.verifier (renderHalo2Verifier r p).toUTF8 = some (z.verifier m) ∧
      Scope.verifierCheck (renderHalo2Verifier r p).toUTF8 = true := by
  refine verifier_scoped scope ?_
  rw [h.link]
  exact certified start numerator m

#assert_axioms Rendered.parse [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
