import Midfall.Compiler.Coverage.SyntaxHash
import Midfall.Compiler.Coverage.SyntaxPcs
import Midfall.Compiler.Coverage.SyntaxComment
import Midfall.Compiler.Coverage.Pcs.Render
import Midfall.Compiler.Coverage.SyntaxCommon

/-! Row spelling at dynamic Yul identifier and numeral slots, with lexical boundaries. -/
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

def Span (s : String) (ts : Toks) :=
  ∀ ⦃ds : Chars⦄ ⦃us : Toks⦄, Fenced ds us → Piece (s.toList ++ ds) (ts ++ us)

theorem numeral (h : Numeral s.toList n) : Span s [toString n] := fun _ _ g => g.number h

theorem decimal (h : n < 2^256) : Span (toString n) [toString n] := numeral (Syntax.decimal h)

theorem hashed (h : n < 2^256) : Span (hashHex n) [toString n] := numeral (Syntax.hash h)

theorem pointer (h : n < 2^256) : Span (hexFilter n) [toString n] := numeral (Syntax.hex h)

theorem identifier (h : Scope.Grammar.Word s) : Span s [s] :=
  fun _ _ g => Syntax.identifier h g.delimiter g.toPiece

theorem closed (s : String) (h : pieceCheck s.toList (projected s.toList) = true) :
    Span s (projected s.toList) := fun _ _ g => (Syntax.closed h).append g.toPiece

theorem Span.pre (h : Span s ts) (t : String)
    (p : pieceCheck t.toList (projected t.toList) = true) :
    Span (t ++ s) (projected t.toList ++ ts) := by
  intro ds us g
  rw [String.toList_append,List.append_assoc,List.append_assoc]
  exact (Syntax.closed p).append (h g)

theorem Span.post (h : Span s ts) (t : String) (p : enclosed t.toList) :
    Span (s ++ t) (ts ++ projected t.toList) := by
  intro ds us g
  rw [String.toList_append,List.append_assoc,List.append_assoc]
  exact h ((Syntax.fence p).more g.toPiece)

theorem Span.join (h : Span s ts) (t : String) (p : enclosed t.toList)
    (a : Span u us) : Span (s ++ t ++ u) (ts ++ projected t.toList ++ us) := by
  intro ds ws g
  simp only [String.toList_append,List.append_assoc]
  exact h ((Syntax.fence p).more (a g))

theorem Span.ends (h : Span s ts) : Piece (row s) ts := by
  have he : Fenced ['\n'] [] := ⟨Syntax.literal (by decide +kernel),by decide⟩
  have ha := (Piece.replicate 20).append (h he)
  simpa only [row,List.append_assoc,List.nil_append,List.append_nil] using ha

theorem Span.line (h : Span s ts) (hc : s.toList = t.toList)
    (ht : ts = body b) : Printed [t] b := by
  cases String.toList_inj.mp hc
  exact Printed.single (ht ▸ h.ends)

theorem literal {ss : List String} (h : pieceCheck (rows ss) (body b) = true) :
    Printed ss b := Syntax.literal h

theorem note (h : Comment s.toList) : Printed ["//" ++ s] [] := by
  apply Printed.single
  rw [row,String.toList_append,List.append_assoc,List.append_assoc]
  exact (Piece.replicate 20).append (Comment.line h)

theorem joinComment {s t : String} (h : Comment s.toList) (g : Comment t.toList) :
    Comment (s ++ t).toList := String.toList_append .. ▸ h.append g

#assert_axioms Span.line [propext, Classical.choice, Quot.sound] native []
#assert_axioms note [propext, Classical.choice, Quot.sound] native []

theorem comment {cs : Chars} (h : Comment cs)
    (he : s.toList = ['/', '/'] ++ cs) : Printed [s] [] := by
  apply Printed.single
  rw [row,he,List.append_assoc,List.append_assoc]
  exact (Piece.replicate 20).append (Comment.line h)

theorem skip (h : Printed [s] []) (g : Printed xs b) : Printed (s::xs) b := h.append g

theorem cons {a : S} (h : Printed [s] [a]) (g : Printed xs b) :
    Printed (s::xs) (a::b) := h.append g

theorem consOf {a : S} (h : pieceCheck (rows [s]) (body [a]) = true)
    (g : Printed xs b) : Printed (s::xs) (a::b) := (literal h).append g

theorem mapped {α : Type} (xs : List α) {f : α → String} {g : α → S}
    (h : ∀ x ∈ xs, Printed [f x] [g x]) : Printed (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact Printed.nil
  | cons x xs ih => exact cons (h x List.mem_cons_self) (ih fun y hy => h _ (List.mem_cons_of_mem _ hy))

#assert_axioms mapped [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
