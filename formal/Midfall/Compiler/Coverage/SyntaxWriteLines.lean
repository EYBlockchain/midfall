import Midfall.Compiler.Coverage.SyntaxWrites

/-! Whitespace-independent composition of a family of typed stores. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Print

open Midfall Midfall.Generator
open Scope Scope.Grammar Backend
open Source (Body Table Toks)
open Backend.Lex (Chars)
open YulSemantics (Stmt Literal ppExpr ppExprs ppStmts ppStmt ppLiteral ppCases pad)
open YulSemantics.EVM

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {d i : Nat} {cs ds : Chars} {s t x : String} {ts us : Toks}
  {e : E} {es : List E} {b : Body} {l : Literal} {xs : Names}

open Direct (Tree Write)
open Direct.Structured (asTree guardBody guardText reject test Output)
open Typing (treeLimit typed_writes typed_store)
open Vm (Term)

variable {γ : Ctx} {u : Vm.Term} {o : Output} {ws : List Write} {a : Names}

theorem jinja {α : Type} (xs : List α) (f : α → String) :
    (jinjaFor xs (fun x _ => f x)).toList = xs.flatMap (fun x => (f x).toList) := by
  have proj : (List.zipIdx xs).map Prod.fst = xs := List.zipIdx_map_fst 0 _
  conv => rhs; rw [← proj]
  simp only [jinjaFor,String.toList_join,List.flatMap_map]

theorem lines {α : Type} (xs : List α) (f : α → String) (code : α → S)
    (h : ∀ x ∈ xs, Piece (f x).toList (statement (code x))) :
    Piece (jinjaFor xs (fun x _ => f x)).toList (body (xs.map code)) := by
  rw [jinja]
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_cons,body]
    exact (h _ List.mem_cons_self).append (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem indented {α : Type} (xs : List α) (f : α → String) (code : α → S)
    (h : ∀ x ∈ xs, Piece (f x).toList (statement (code x))) (hp : Piece s.toList []) :
    Piece (jinjaFor (xs.map f) (fun x _ => s ++ x)).toList (body (xs.map code)) := by
  have eq : (jinjaFor (xs.map f) (fun x _ => s ++ x)).toList =
      (jinjaFor xs (fun x _ => s ++ f x)).toList := by rw [jinja,jinja,List.flatMap_map]
  rw [eq]
  refine lines xs (fun x => s ++ f x) code ?_
  intro x hx
  rw [String.toList_append]
  exact hp.append (h _ hx)

theorem Full.piece (h : Full s ts) : Piece s.toList ts := by
  rw [← display_zero s]
  exact h 0

theorem writes (h : Writes.Valid treeLimit ws) (hp : Piece s.toList []) :
    Piece (jinjaFor (ws.map Write.text) (fun x _ => s ++ x)).toList
      (body (ws.map Write.emit)) :=
  indented ws _ _ (fun w hw => (Typing.print_store (h w hw)).piece) hp

theorem prefix12 : Piece "\n            ".toList [] := literal (by decide +kernel)
theorem prefix16 : Piece "\n                ".toList [] := literal (by decide +kernel)
theorem prefix24 : Piece "\n                        ".toList [] := literal (by decide +kernel)

theorem direct_writes (h : Writes.Valid treeLimit ws) :
    Piece (Direct.indent (ws.map Write.text)).toList (body (ws.map Write.emit)) :=
  writes h prefix12

theorem indent_append (xs ys : List String) :
    (Direct.indent (xs ++ ys)).toList =
      (Direct.indent xs).toList ++ (Direct.indent ys).toList := by
  simp only [Direct.indent,jinja,List.flatMap_append]

theorem wrap (h : Piece (Direct.indent xs).toList ts) :
    Piece (Direct.indent (["{"] ++ xs ++ ["}"])).toList (braces ts) := by
  rw [indent_append,indent_append]
  have left : Piece (Direct.indent ["{"]).toList ["{"] := literal (by decide +kernel)
  have right : Piece (Direct.indent ["}"]).toList ["}"] := literal (by decide +kernel)
  exact (left.append h).append right

#assert_axioms jinja [propext, Classical.choice, Quot.sound] native []
#assert_axioms lines [propext, Classical.choice, Quot.sound] native []
#assert_axioms indented [propext, Classical.choice, Quot.sound] native []
#assert_axioms writes [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct_writes [propext, Classical.choice, Quot.sound] native []
#assert_axioms indent_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms wrap [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Print
