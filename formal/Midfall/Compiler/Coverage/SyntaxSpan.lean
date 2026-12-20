import Midfall.Compiler.Coverage.SyntaxFence
import Midfall.Compiler.Coverage.SyntaxComment

/-! A template segment may end with an open line comment. Borrow one
newline from the next segment and return one to its predecessor. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax

open Midfall Midfall.Generator
open Scope Scope.Grammar Backend
open Source (Body Table Toks)
open Backend.Lex (Chars)
open YulSemantics (Stmt Literal ppExpr ppExprs ppStmts ppStmt ppLiteral ppCases pad)
open YulSemantics.EVM

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

def Shifted (cs : Chars) (ts : Toks) : Prop :=
  ∃ ds, cs = '\n' :: ds ∧ Piece ds ts

def Span (s : String) (ts : Toks) : Prop := Shifted (s.toList ++ ['\n']) ts

variable {s t : String} {xs ys zs : Chars} {ts us : Toks}

theorem Shifted.of_piece (h : xs.head? = some '\n') (p : Piece (xs.tail ++ ys) ts) :
    Shifted (xs ++ ys) ts := by
  cases xs with
  | nil => contradiction
  | cons c xs =>
    have hc : c = '\n' := Option.some.inj h
    subst c
    exact ⟨_,rfl,p⟩

theorem Span.empty : Span "" [] := ⟨[],rfl,Piece.empty⟩

theorem Span.take (h : Span s ts) (k : Shifted xs us) :
    Shifted (s.toList ++ xs) (ts ++ us) := by
  obtain ⟨a,ha,hp⟩ := h
  obtain ⟨b,rfl,hq⟩ := k
  refine ⟨_,?_,hp.append hq⟩
  rw [show '\n'::b = ['\n'] ++ b from rfl,←List.append_assoc,ha,List.cons_append]

theorem Span.append (h : Span s ts) (k : Span t us) : Span (s ++ t) (ts ++ us) := by
  rw [Span,String.toList_append,List.append_assoc]
  exact h.take k

theorem Shifted.full (h : Shifted xs ts) : Piece xs ts := by
  obtain ⟨_,rfl,h⟩ := h
  exact (show Piece ['\n'] [] from literal (by decide +kernel)).append h

theorem Span.finish (h : Span s ts) (k : Shifted t.toList us) :
    Piece (s ++ t).toList (ts ++ us) := by
  rw [String.toList_append]
  exact (h.take k).full

theorem Shifted.span (h : Shifted s.toList ts) : Span s ts := by
  obtain ⟨d,e,hp⟩ := h
  rw [Span,e,List.cons_append]
  refine ⟨_,rfl,?_⟩
  simpa only [List.append_nil] using hp.append (show Piece ['\n'] [] from literal (by decide +kernel))

theorem Span.optional (b : Bool) (h : Span s ts) :
    Span (if b then s else "") (if b then ts else []) := by
  cases b
  · exact .empty
  · exact h

#assert_axioms Shifted.of_piece [propext, Classical.choice, Quot.sound] native []
#assert_axioms Span.take [propext, Classical.choice, Quot.sound] native []
#assert_axioms Span.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Span.finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shifted.span [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
