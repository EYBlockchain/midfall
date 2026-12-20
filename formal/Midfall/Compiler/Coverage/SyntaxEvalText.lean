import Midfall.Compiler.Coverage.SyntaxEvalPost
import Midfall.Compiler.Coverage.SyntaxEvalOpening
import Midfall.Compiler.Evaluator.Generate

/-! Compose the recovered Yul bodies with the exact source of the evaluator. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Eval

open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open YulSemantics.EVM
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator.PlanNew (pn)
open Midfall.LoweringV3 (cAddr)
open Evaluator
open Scope.Grammar (body statement declaration braces)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {l : Vm.Plan} {ext : QuotientExternal} {o : CertOut} {q : PlannedQuotient}
  {a : Window} {d : Ports} {c : PartialCtx}

variable {p : QuotientProgram} {a' : Qvm.Replies}

def raw (a : Window) (c : PartialCtx) (n : Nat) : Body :=
  introBody a ++ Solidity.vmNumerator c ++ emitFinish n

def text (a : Window) (c : PartialCtx) (n : Nat) : String :=
  checkedStart a ++ Template.notes ++ renderQuotientHelpers c ++
    renderQuotientNumeratorBlock c ++ exitLines n

private theorem body_composition {s x t u v : String} {a b c : Body}
    (hx : x.toList.head? = some '\n')
    (h : Piece (s.toList ++ ['\n']) (body a))
    (k : Piece (x.toList.tail ++ (t.toList ++ u.toList)) (body b))
    (f : Piece v.toList (body c)) :
    Piece (s ++ x ++ t ++ u ++ v).toList (body (a ++ b ++ c)) := by
  have he : x.toList = ['\n'] ++ x.toList.tail := by
    cases h : x.toList with
    | nil => simp [h] at hx
    | cons d ds =>
      simp only [h,List.head?_cons,Option.some.injEq] at hx
      subst d
      rfl
  have hc := (h.append k).append f
  simp only [String.toList_append,Envelope.body_append]
  rw [he]
  simpa only [List.append_assoc] using hc

theorem text_ok (h : Qvm.Certificate c p a') (hd : d.Fits) (ha : d.Contains a) :
    Piece (text a c d.count).toList (body (raw a c d.count)) :=
  body_composition (x := Template.notes) (by delta Template.notes
                                             simp only [Text.literalChars]
                                             rfl)
    (start_ok hd ha) (body_ok h) (end_ok hd.count)

def file (l : Vm.Plan) (ext : QuotientExternal) (a : Window) (c : PartialCtx) :=
  Template.render (context l ext) (guardLines a) (renderQuotientHelpers c)
    (renderQuotientNumeratorBlock c)

def console (l : Vm.Plan) (ext : QuotientExternal) (a : Window) (c : PartialCtx) : Parsed :=
  ⟨constants l ext,raw a c (ports l ext).count⟩

private theorem parts (l : Vm.Plan) (ext : QuotientExternal) (a : Window) (c : PartialCtx) :
    file l ext a c =
      (Template.beginFile ++ Template.modulus) ++ rows l ext ++ ("\n\n" ++ Template.intro) ++
        text a c (ports l ext).count ++ Template.close := by
  have nt : Template.tracing (context l ext) = "" := rfl
  have count : (context l ext).simpleSelectorCols.length = (ports l ext).count := rfl
  simp only [file,Template.render,columns,nt,EvaluatorCtx.numSimpleSelectors,count,
    text,checkedStart,exitLines,String.empty_append,String.append_assoc]

theorem cut (l : Vm.Plan) (ext : QuotientExternal) (a : Window) (c : PartialCtx) :
    (file l ext a c).toList =
      Lex.join (Lex.join (Lex.join (Lex.join heading (rows l ext).toList) beginFallback)
        (text a c (ports l ext).count).toList) Template.close.toList.tail := by
  have he : Template.close.toList = '\n' :: Template.close.toList.tail := by
    delta Template.close; simp only [Text.literalChars]; rfl
  rw [parts,String.toList_append,String.toList_append,String.toList_append,
    String.toList_append,cut_banner,String.toList_append,he]
  have cut' : "\n\n".toList ++ Template.intro.toList = '\n' :: beginFallback ++ ['\n'] := by
    simpa only [Text.literalChars] using cut_intro
  rw [cut']
  simp only [Lex.join,List.append_assoc,List.cons_append,List.nil_append,List.tail_cons]

#assert_axioms text_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms cut [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Eval
