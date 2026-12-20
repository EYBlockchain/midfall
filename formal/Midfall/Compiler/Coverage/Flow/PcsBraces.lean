import Midfall.Compiler.Coverage.Flow.PcsSpelling

/-! Lexical composition under the generated loop and conditional delimiters. -/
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

open Scope.Grammar (braces)

theorem Span.header (h : Span s ts) (hc : s.toList = t.toList) (ht : ts = us) :
    Piece (row t) us := by
  cases String.toList_inj.mp hc
  cases ht
  exact h.ends

theorem loop {ini post : Body} {e : E}
    (head : Piece (row s) (["for"] ++ braces (body ini) ++ expression e ++
      braces (body post) ++ ["{"])) (hb : Printed xs b) :
    Printed (s :: (xs ++ ["}"])) [yfor ini e post b] := by
  have last : Piece (row "}") ["}"] := Syntax.literal (by decide +kernel)
  have hh := (head.append hb).append last
  simpa only [Printed,rows,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,
    List.append_nil,body,statement,yfor,braces,List.append_assoc,List.cons_append,
    List.nil_append] using hh

theorem cond {e : E}
    (head : Piece (row s) (["if"] ++ expression e ++ ["{"])) (hb : Printed xs b) :
    Printed (s :: (xs ++ ["}"])) [yif e b] := by
  have last : Piece (row "}") ["}"] := Syntax.literal (by decide +kernel)
  have hh := (head.append hb).append last
  simpa only [Printed,rows,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,
    List.append_nil,body,statement,yif,braces,List.append_assoc,List.cons_append,
    List.nil_append] using hh

#assert_axioms loop [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
