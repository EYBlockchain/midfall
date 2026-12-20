import Midfall.Compiler.Coverage.SyntaxSpan
import Midfall.Compiler.Coverage.SyntaxWriteLines

/-! Dynamic lines in a Jinja region may start after an open line comment. -/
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

variable {s t : String} {ts : Toks}

theorem Span.lines {α : Type} (xs : List α) (f : α → String) (code : α → S)
    (h : ∀ x ∈ xs, Span (f x) (statement (code x))) :
    Span (jinjaFor xs (fun x _ => f x)) (body (xs.map code)) := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    have e : jinjaFor (x::xs) (fun x _ => f x) = f x ++ jinjaFor xs (fun x _ => f x) := by
      apply String.toList_inj.mp
      rw [Print.jinja,List.flatMap_cons,String.toList_append,Print.jinja]
    rw [e,List.map_cons,body]
    exact (h _ List.mem_cons_self).append (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem Span.writes {ws : List Direct.Write} (h : Writes.Valid Typing.treeLimit ws)
    (hp : Shifted s.toList []) :
    Span (jinjaFor (ws.map Direct.Write.text) (fun x _ => s ++ x))
      (body (ws.map Direct.Write.emit)) := by
  have e : jinjaFor (ws.map Direct.Write.text) (fun x _ => s ++ x) =
      jinjaFor ws (fun x _ => s ++ x.text) := by
    apply String.toList_inj.mp
    rw [Print.jinja,Print.jinja,List.flatMap_map]
  rw [e]
  refine Span.lines ws (fun x => s ++ x.text) Direct.Write.emit ?_
  intro x hx
  apply Shifted.span
  obtain ⟨ds,es,hs⟩ := hp
  rw [String.toList_append,es,List.cons_append]
  exact ⟨_,rfl,hs.append (Typing.print_store (h x hx)).piece⟩

theorem Shifted.prefix16 : Shifted "\n                ".toList [] :=
  ⟨List.replicate 16 ' ',by kernel_rfl,Piece.replicate 16⟩

theorem Shifted.prefix24 : Shifted "\n                        ".toList [] :=
  ⟨List.replicate 24 ' ',by kernel_rfl,Piece.replicate 24⟩

#assert_axioms Span.lines [propext, Classical.choice, Quot.sound] native []
#assert_axioms Span.writes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shifted.prefix16 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shifted.prefix24 [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
