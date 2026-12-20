import Midfall.Compiler.Coverage.SyntaxFence

/-! Lexical obligations of the generated PCS rows, independent of shell and layout. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Pcs
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open Backend.Lex.Local (Glyph flush scan note words)
open YulSemantics.EVM
open Midfall.LoweringV3 (cAddr)
open Midfall.LoweringV2 (Model constTableOf)


def row (s : String) := List.replicate 20 ' ' ++ s.toList ++ ['\n']

def rows (xs : List String) := xs.flatMap row

def Printed (xs : List String) (b : Body) : Prop := Piece (rows xs) (body b)

variable {a b : Body} {xs ys : List String}

theorem body_append (a b : Body) : body (a ++ b) = body a ++ body b := by
  induction a with
  | nil => simp [body]
  | cons x xs ih => simp only [List.cons_append,body,ih,List.append_assoc]

theorem Printed.append (h : Printed xs a) (g : Printed ys b) : Printed (xs ++ ys) (a ++ b) := by
  rw [Printed,rows,List.flatMap_append,body_append]
  exact Piece.append h g

theorem Printed.nil : Printed [] [] := Piece.empty

theorem Printed.single {s : String} (h : Piece (row s) (body a)) : Printed [s] a := by
  rw [Printed,rows,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact h

theorem Printed.flatten {xs : List (List String)} {bs : List Body}
    (h : List.Forall₂ Printed xs bs) : Printed xs.flatten bs.flatten := by
  induction h with
  | nil => exact Printed.nil
  | cons h _ ih => exact h.append ih

theorem Printed.flatMap {α : Type} (xs : List α) {f : α → List String} {g : α → Body}
    (h : ∀ x ∈ xs, Printed (f x) (g x)) : Printed (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact Printed.nil
  | cons x xs ih => exact (h x List.mem_cons_self).append (ih fun y hy => h _ (List.mem_cons_of_mem _ hy))

#assert_axioms Printed.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.flatten [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.flatMap [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Pcs
