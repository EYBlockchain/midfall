import Midfall.Compiler.Coverage.SyntaxEvalRows
import Midfall.Compiler.Evaluator.Generate

/-! The license, compiler version, contract and fallback entry as token streams. -/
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

open Scope.Grammar (Unambiguous Stream code)
open Parity (Token)
open Midfall.Assumptions (r)

def banner : {cs : Chars // (Template.beginFile ++ Template.modulus).toList = cs} :=
  ⟨_,by delta Template.beginFile Template.modulus; simp only [String.toList_append,Text.literalChars]; rfl⟩

def heading := banner.val.dropLast

def initial := Source.start contractName ++ declaration ("FR_MODULUS",r)

theorem cut_banner : (Template.beginFile ++ Template.modulus).toList = heading ++ ['\n'] := by
  rw [banner.property]
  decide +kernel

def fallbackInfo : {cs : Chars // Template.intro.toList = cs} :=
  ⟨_,by delta Template.intro; simp only [Text.literalChars]; rfl⟩

def beginFallback := '\n' :: fallbackInfo.val.dropLast

theorem cut_intro : ['\n','\n'] ++ Template.intro.toList = '\n' :: beginFallback ++ ['\n'] := by
  rw [fallbackInfo.property]
  decide +kernel

theorem first :
    ∃ ts, Lex.Both heading initial ts ∧ Stream ts ∧ Lex.Clear ts := by
  obtain ⟨ts,h,k⟩ := (Lex.check_iff (fun ts => Lex.start ts && decide (Lex.Clear ts))
    heading initial (by decide +kernel)).mp (by decide +kernel)
  rw [Bool.and_eq_true,Lex.start_iff,decide_eq_true_eq] at k
  exact ⟨ts,h,k⟩

def MarksFallback (ts : List Token) := Lex.Clear ts ∧ ∃ t ∈ code ts, t.spelling = "fallback"
instance (ts : List Token) : Decidable (MarksFallback ts) := by unfold MarksFallback; infer_instance

theorem entry_point :
    Lex.Rich MarksFallback beginFallback (introTokens ++ ["{"]) := by
  exact Lex.rich (by decide +kernel)

theorem conclusion : Lex.Segment Template.close.toList.tail ["}","}","}"] := by
  simp only [Template.close,Text.literalChars]
  exact Lex.Local.verified_ok (by decide +kernel)

#assert_axioms cut_banner [propext, Classical.choice, Quot.sound] native []
#assert_axioms cut_intro [propext, Classical.choice, Quot.sound] native []
#assert_axioms first [propext, Classical.choice, Quot.sound] native []
#assert_axioms entry_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms conclusion [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Eval
