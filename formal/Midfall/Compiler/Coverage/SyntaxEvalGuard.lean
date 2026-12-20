import Midfall.Compiler.Coverage.SyntaxEvalLayout
import Midfall.Compiler.Evaluator.Generate

/-! The validated stream tests are emitted in order and have bounded addresses. -/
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

open Direct (num)
open GenAst

def load : Body :=
  [yif (yop .gt [yop .mload [ylit 64],yvar "QUOTIENT_OUTPUT_MPTR"])
      [yexpr (yop .revert [ylit 0,ylit 0])],
   guardZero (yop .eq [yop .calldatasize [], yvar "QUOTIENT_FRAME_LEN"]),
   yexpr (yop .calldatacopy [yvar "QUOTIENT_FRAME_BASE",ylit 0,yvar "QUOTIENT_FRAME_LEN"])]

def bindField : Scope.S := ylet "r" (yvar "FR_MODULUS")

def introBody (a : Window) := load ++ guards a ++ [bindField]

def guardText (a : Window) (i : Nat) : String :=
  "\n            if iszero(eq(mload(" ++ hexFilter (a.base+32*i) ++ "), " ++
      hexPaddedFilter 64 (a.atWord i).toNat ++ ")) { revert(0, 0) }"

theorem load_ok : Piece Template.load.toList (body load) := by
  delta Template.load
  simp only [Text.literalChars]
  exact literal (by decide +kernel)

theorem guard_ok (hd : d.Fits) (ha : d.Contains a) (i : Nat) (hi : i < a.count) :
    Span (guardText a i) (statement (guardWord a i)) := by
  have hn := (hd.word_in_frame ha hi).2
  have hv : a.base + 32*i < 2^256 := by omega
  have p : Piece "            if iszero(eq(mload(".toList
      ["if","iszero","(","eq","(","mload","("] := literal (by decide +kernel)
  have m : Piece "), ".toList [")",","] := literal (by decide +kernel)
  have f : Piece ")) { revert(0, 0) }".toList
      [")",")","{","revert","(","0",",","0",")","}"] := literal (by decide +kernel)
  have k := (Printed.full (BitVec.isLt (a.atWord i))).toNumeral.emit
    (by decide +kernel : Delimiter ")) { revert(0, 0) }".toList) f
  have w := (hex hv).emit (show Delimiter ("), ".toList ++ _) from
    Delimiter.append (by decide +kernel) _) (m.append k)
  apply Shifted.span
  rw [guardText]
  simp only [String.toList_append,List.append_assoc]
  exact ⟨_,by kernel_rfl,p.append w⟩

theorem guards_ok (hd : d.Fits) (ha : d.Contains a) :
    Span (guardLines a) (body (guards a)) := by
  have e : guardLines a = jinjaFor (List.range a.count) (fun i _ => guardText a i) := by
    apply String.toList_inj.mp
    rw [guardLines,String.toList_join,List.flatMap_map,Print.jinja]
    rfl
  rw [e]
  exact Span.lines _ (guardText a) (guardWord a)
    (fun i hi => guard_ok hd ha i (List.mem_range.mp hi))

theorem bind_ok : Shifted (Template.bindField.toList ++ ['\n']) (body [bindField]) := by
  change Span Template.bindField _
  delta Template.bindField
  span_runs

def checkedStart (a : Window) : String :=
  Template.load ++ Template.notice ++ guardLines a ++ Template.bindField

theorem start_ok (hd : d.Fits) (ha : d.Contains a) :
    Piece ((checkedStart a).toList ++ ['\n']) (body (introBody a)) := by
  have h : Span Template.notice [] := by delta Template.notice; span_runs
  have k := load_ok.append (((h.append (guards_ok hd ha)).take bind_ok).full)
  simpa only [checkedStart,introBody,String.toList_append,List.append_assoc,Envelope.body_append,
    List.nil_append] using k

#assert_axioms load_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms guard_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms guards_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms bind_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms start_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Eval
