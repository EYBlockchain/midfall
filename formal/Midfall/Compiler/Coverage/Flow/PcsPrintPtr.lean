import Midfall.Compiler.Coverage.Flow.PcsSpelling

/-! Pointer literals and references to named reserved slots in the PCS source. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E)
open Source (Body Toks)
open Scope.Grammar (body expression statement)
open GenAst GenAstPcs

namespace PcsText

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open Coverage.Syntax (Piece Fenced Comment Numeral projected pieceCheck enclosed)
open Coverage.Syntax.Pcs (Printed row rows)
open Backend.Lex (Chars)
open Backend
variable {s t u : String} {ts us : Toks} {b : Body} {xs ys : List String}
    {n i j k p : Nat} {z : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

inductive Readable : Generator.Value → Prop where
  | number {n : Nat} (h : n < 2^256) : Readable (.integer n)
  | named {x : String} (h : Scope.Grammar.Word x) (hc : x ∈ Syntax.Typing.common) :
      Readable (.identifier x 0)

theorem Span.eq (h : Span s ts) (hc : s = t) (ht : ts = us) : Span t us := by
  subst t us
  exact h

theorem Readable.print {v : Generator.Value} (h : Readable v) :
    Span (printPtr v) (expression (valueExpr v)) := by
  cases h with
  | @number n hn =>
    exact (pointer hn).eq (by
      simp [printPtr,printValue,fmtHex,show ¬(n:Int) < 0 by omega]) (by simp [valueExpr,ylit,expression,Scope.Grammar.literal])
  | @named x hx _ => exact identifier hx

theorem Readable.word {w : Generator.Word} (h : Readable w.ptr.value) :
    Span (wordKey w) (expression (wordExpr w)) := by
  cases hl : w.ptr.loc with
  | calldata =>
    exact ((h.print.pre "calldataload(" (by decide +kernel)).post ")" (by decide +kernel)).eq
      (by rw [wordKey,hl,printWord]; rfl) (by
        simp only [wordExpr,hl,yop,expression,Scope.Grammar.arguments,List.isEmpty_nil,
          ite_true,List.append_nil]; kernel_rfl)
  | memory =>
    exact ((h.print.pre "mload(" (by decide +kernel)).post ")" (by decide +kernel)).eq
      (by rw [wordKey,hl,printWord]; rfl) (by
        simp only [wordExpr,hl,yop,expression,Scope.Grammar.arguments,List.isEmpty_nil,
          ite_true,List.append_nil]; kernel_rfl)

#assert_axioms Readable.word [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
