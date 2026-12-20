import Midfall.Compiler.Coverage.Flow.PcsSpelling

/-! Rotation walk rows spell the exact generated forward and reverse stores. -/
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

theorem walkStore (xs : List Int) (x : Int) (h : xs.length ≤ 2^128) :
    Printed (((xs.findIdx? fun r => r == x).map fun i =>
      "mstore(add(ROT_POINTS_MPTR, " ++ hashHex (i * wordBytes)
        ++ "), x_pow_of_omega)").toList)
      (((xs.findIdx? fun r => r == x).map fun i =>
        mstoreAdd "ROT_POINTS_MPTR" (i * wordBytes) (yvar "x_pow_of_omega")).toList) := by
  cases hx : xs.findIdx? fun r => r == x with
  | none => exact Printed.nil
  | some i =>
    have hi := (List.findIdx?_eq_some_iff_getElem.mp hx).1
    have hm : i * wordBytes < 2^256 := by change i * 32 < _; omega
    exact (((hashed hm).pre "mstore(add(ROT_POINTS_MPTR, " (by decide +kernel)).post
      "), x_pow_of_omega)" (by decide +kernel)).line rfl (by kernel_rfl)

theorem walkComment (n : Nat) :
    Printed ["// " ++ toString n ++ " distinct rotation(s)"] [] := by
  refine comment (((show Comment " ".toList by decide).append (Comment.decimal n)).append
    (show Comment " distinct rotation(s)".toList by decide)) ?_
  simp only [String.toList_append,List.append_assoc]
  rfl

theorem walk (xs : List Int) (ps : List (List Int)) (h : xs.length ≤ 2^128) :
    Printed (Pcs.Render.walk xs)
      (pcsBlock1Ast xs (intMaxOr 0 xs) (intMinOr 0 xs) false ps) := by
  simp only [Pcs.Render.walk,pcsBlock1Ast,Bool.false_eq_true,ite_false,List.append_nil]
  refine Printed.append (Printed.append (Printed.append (skip (walkComment _) ?_)
    (walkStore xs 0 h)) ?_) ?_
  · exact literal (by decide +kernel)
  · apply Printed.flatMap
    intro r _
    exact consOf (by decide +kernel) (walkStore xs r h)
  · split
    · refine Printed.append (literal (by decide +kernel)) ?_
      apply Printed.flatMap
      intro r _
      exact consOf (by decide +kernel) (walkStore xs r h)
    · exact Printed.nil

#assert_axioms walk [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
