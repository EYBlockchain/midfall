import Midfall.Compiler.Coverage.SyntaxEvalGuard
import Midfall.Compiler.Evaluator.Generate

/-! Surface syntax for the result words, optional selector loop and direct EVM return. -/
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

open GenAst

def output := yvar "QUOTIENT_OUTPUT_MPTR"
def emitStart : Body :=
  [yexpr (yop .mstore [output,yvar "QUOTIENT_MAGIC"]),
   copyOne (second output) (yvar "QUOTIENT_EVAL_MPTR")]
def emitPack (n : Nat) : Body :=
  copyWords n (compact output) (yop .add [yvar "SELECTOR_ACC_MPTR",idx])
def emitEnd : Body := [yexpr (yop .ret [output,yvar "QUOTIENT_OUTPUT_LEN"])]
def emitFinish (n : Nat) : Body := emitStart ++ emitPack n ++ emitEnd
def exitLines (n : Nat) : String :=
  Template.store ++ (if 0 < n then Template.pack n else "") ++ Template.returnFrame

theorem pack_ok {n : Nat} (hn : n < 2^256) :
    Piece (if 0 < n then Template.pack n else "").toList (body (emitPack n)) := by
  by_cases h : n = 0
  · subst n; exact Piece.empty
  · rw [ite_eq_left (Nat.pos_of_ne_zero h),emitPack,copyWords,ite_eq_right h]
    rw [Text.extend_empty]
    delta Template.pack
    simp only [Text.extend_append]
    simp only [Text.extend,Text.decimal_chars,Text.literalChars]
    lexical_runs
    exact hn

theorem end_ok {n : Nat} (hn : n < 2^256) :
    Piece (exitLines n).toList (body (emitFinish n)) := by
  have s : Piece Template.store.toList (body emitStart) := by
    delta Template.store
    simp only [Text.literalChars]
    exact literal (by decide +kernel)
  have e : Piece Template.returnFrame.toList (body emitEnd) := by
    delta Template.returnFrame
    simp only [Text.literalChars]
    exact literal (by decide +kernel)
  rw [exitLines,String.toList_append,String.toList_append,emitFinish,
    Envelope.body_append,Envelope.body_append]
  exact (s.append (pack_ok hn)).append e

theorem notes :
    Piece (Template.notes.toList.tail ++ (Qvm.helper.val.toList ++ ['\n']))
      (body (emitQuotientHelpersAt false)) := by
  delta Template.notes
  simp only [Qvm.helper,Text.literalChars]
  exact literal (by decide +kernel)

theorem body_ok {p : QuotientProgram} {replies : Qvm.Replies} (h : Qvm.Certificate c p replies) :
    Piece (Template.notes.toList.tail ++
      ((renderQuotientHelpers c).toList ++ (renderQuotientNumeratorBlock c).toList))
      (body (Solidity.vmNumerator c)) := by
  rw [Qvm.parsed h.active h.bounds h.valid h.pow,Qvm.program,Envelope.body_append,
    body,body,List.append_nil,statement,Qvm.helper.property c h.pow h.limb h.wide]
  obtain ⟨d,hd,ht⟩ := Qvm.shifted h.active h.bounds h.valid
  rw [hd,show '\n' :: d = ['\n'] ++ d from rfl]
  simpa only [List.append_assoc] using notes.append ht

#assert_axioms pack_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms end_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms notes [propext, Classical.choice, Quot.sound] native []
#assert_axioms body_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Eval
