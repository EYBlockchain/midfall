import Midfall.Compiler.Backend.Profile

/-!
Character-list evaluators for the remaining common templates.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Text

open Midfall Midfall.Generator


open Midfall.LoweringV2

set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

def constructorChars (ctx : PartialCtx) :
    {cs : Chars // (renderConstructors (releaseCtx ctx)).toList = cs} :=
  ⟨_,by
    delta renderConstructors releaseCtx
    simp only [literalChars]
    rfl⟩

theorem trace_disabled (ctx : PartialCtx) : renderTraceAndGasHelpers (releaseCtx ctx) = "" := rfl


def transcriptChars (ctx : PartialCtx) : {cs : Chars //
    (renderTranscriptProofParser (releaseCtx ctx)).toList = cs} :=
  ⟨_,by
    rewrite [extend_empty]
    delta renderTranscriptProofParser releaseCtx
    simp only [Bool.false_eq_true,ite_false,extend_append]
    simp only [extend,decimal_chars,hex_eq,String.toList_append,toList_ite,jinja_chars,literalChars]
    rfl⟩

#assert_axioms transcriptChars [propext, Classical.choice, Quot.sound] native []


def pairChars (ctx : PartialCtx) : {cs : Chars //
    (renderFinalPairing (releaseCtx ctx)).toList = cs} :=
  ⟨_,by
    rewrite [extend_empty]
    delta renderFinalPairing releaseCtx
    simp only [Bool.false_eq_true,ite_false,extend_append]
    simp only [extend,literalChars]
    rfl⟩

#assert_axioms pairChars [propext, Classical.choice, Quot.sound] native []


def pcsChars (ctx : PartialCtx) (lines : List (List Chars)) : {cs : Chars //
    (renderPcs (releaseCtx ctx) (lines.map (List.map String.ofList))).toList = cs} :=
  ⟨_,by
    rewrite [extend_empty]
    delta renderPcs releaseCtx
    simp only [Bool.false_eq_true,ite_false,Bool.false_and,extend_append]
    simp only [extend,decimal_chars,String.toList_append,jinja_chars,literalChars]
    simp only [List.zipIdx_map,List.flatMap_map,Prod.map_fst,
      Prod.map_snd,id_eq,String.toList_ofList]
    rfl⟩

#assert_axioms pcsChars [propext, Classical.choice, Quot.sound] native []


def returnChars (ctx : PartialCtx) :
    {cs : Chars // (renderTraceReturn (releaseCtx ctx)).toList = cs} :=
  ⟨_,by
    delta renderTraceReturn releaseCtx
    simp only [Bool.false_eq_true,ite_false,String.toList_append,literalChars]
    rfl⟩

#assert_axioms returnChars [propext, Classical.choice, Quot.sound] native []


def notice : String :=
  includeGlue ++ vhVerifyNotice ++ vhNatSpecA ++ vhGasFailure ++ vhNatSpecB ++
  vhViewReturns ++ vhGuardOpen ++ hexFilter 4 ++ vhGuardSep1 ++ hexFilter 64 ++
  vhGuardSep2 ++ hexFilter 36 ++ vhGuardSep3 ++ hexFilter 4 ++ vhGuardClose ++
  vhNonEmbeddedVk ++ "" ++ vhMainAssemblyOpen

theorem notice_eq {r : RootCtx} (h : Simple r.base)
    (h1 : r.abiSelectorBytes = 4) (h2 : r.abiProofHeadOffset = 64)
    (h3 : r.abiInstancesHeadCptr = 36) : verifierNoticeSection r = notice := by
  simp only [verifierNoticeSection,h.probe,h.trace,h.gas,h.embedded,h.ext,h1,h2,h3,
    Bool.false_eq_true,ite_false]
  rfl

def noticeChars : {cs : Chars // notice.toList = cs} :=
  ⟨_,by
    rewrite [extend_empty]
    delta notice includeGlue vhVerifyNotice vhNatSpecA vhGasFailure vhNatSpecB vhViewReturns
      vhGuardOpen vhGuardSep1 vhGuardSep2 vhGuardSep3 vhGuardClose vhNonEmbeddedVk vhMainAssemblyOpen
    simp only [extend_append]
    simp only [extend,hex_eq,literalChars]
    rfl⟩

#assert_axioms noticeChars [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Text
