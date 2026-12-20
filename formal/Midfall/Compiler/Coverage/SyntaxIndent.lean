import Midfall.Compiler.Coverage.SyntaxFence
import Midfall.Compiler.Coverage.SyntaxRows
import Midfall.Compiler.Backend.DirectEvaluation

/-! Exact effect of the compiler’s split-then-indent routine on Yul pretty-printed code. -/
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

variable {d i : Nat} {cs ds : Chars} {s t x : String} {ts us ws : Toks}
  {e : E} {es : List E} {b : Body} {l : Literal} {xs : Names}


open Text (splitLoop splitChars margin matchHead)

def flow (d : Nat) (cs : Chars) : Chars :=
  cs.flatMap (fun c => c :: if c = '\n' then List.replicate d ' ' else [])

def display (d : Nat) (s : String) := flow d s.toList

theorem flow_append (d : Nat) (cs ds : Chars) :
    flow d (cs ++ ds) = flow d cs ++ flow d ds := List.flatMap_append

theorem flow_clean (h : '\n' ∉ cs) (d : Nat) : flow d cs = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.mem_cons,not_or] at h
    rw [show c::cs = [c] ++ cs from rfl,flow_append,ih h.2]
    simp [flow,Ne.symm h.1]

theorem display_append (d : Nat) (s t : String) :
    display d (s ++ t) = display d s ++ display d t := by
  rw [display,String.toList_append,flow_append]; rfl

theorem display_zero (s : String) : display 0 s = s.toList := by
  simp [display,flow]

theorem display_clean (h : '\n' ∉ s.toList) (d : Nat) :
    display d s = s.toList := flow_clean h d

theorem display_lf (d : Nat) : display d "\n" = '\n' :: List.replicate d ' ' := by
  simp only [display,flow,Text.literalChars,List.flatMap_cons,List.flatMap_nil,ite_true,List.append_nil]

theorem leading (d : Nat) :
    Piece ('\n' :: List.replicate d ' ') [] :=
  (show Piece ['\n'] [] from literal (by decide +kernel)).append (Piece.replicate d)

theorem spaces (n : Nat) : ("".pushn ' ' n).toList = List.replicate n ' ' := by
  rw [String.pushn_eq_repeat_push]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show Nat.repeat (fun s : String => s.push ' ') (n+1) "" =
      (Nat.repeat (fun s : String => s.push ' ') n "").push ' ' by rfl,
      String.toList_push,ih,List.replicate_add]
    rfl

theorem display_pad (d i : Nat) : display d (pad i) = List.replicate (4*i) ' ' := by
  rw [display,pad,spaces,flow_clean]
  simp

def marginChars : Chars := '\n' :: List.replicate 12 ' '

private theorem margin_run (cs acc : Chars) :
    margin (splitLoop ['\n'] cs.length cs acc) = marginChars ++ acc.reverse ++ flow 12 cs := by
  induction cs generalizing acc with
  | nil =>
    simp only [List.length_nil,splitLoop,margin,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      flow]
    rfl
  | cons x xs ih =>
    rw [List.length_cons,splitLoop,matchHead]
    by_cases h : '\n' = x
    · subst x
      simp only [ite_true]
      change (marginChars ++ acc.reverse) ++ margin (splitLoop ['\n'] xs.length xs []) = _
      rw [ih,List.reverse_nil,List.append_nil,List.append_assoc]
      rfl
    · rw [ite_eq_right h,ih,List.reverse_cons]
      rw [show x::xs = [x] ++ xs from rfl,flow_append]
      have he : flow 12 [x] = [x] := flow_clean (by simp [h]) _
      simp only [he,List.append_assoc]

theorem indent (s : String) :
    (Direct.indent (s.splitOn "\n")).toList = marginChars ++ display 12 s := by
  rw [Text.indent_eq,Text.split,List.map_map]
  simp only [Function.comp_def,String.toList_ofList]
  change margin ((splitLoop ['\n'] s.toList.length s.toList []).map id) = _
  rw [List.map_id_fun,id_eq,margin_run,List.reverse_nil,List.append_nil]
  rfl

#assert_axioms display_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms display_pad [propext, Classical.choice, Quot.sound] native []
#assert_axioms indent [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Print
