import Midfall.Compiler.Coverage.Flow.PcsPrintPtr
import Midfall.Compiler.Coverage.Flow.PcsNames
import Midfall.Compiler.Coverage.Flow.PcsBraces

/-! Individual rows of the direct and staged evaluation loops. -/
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

def evalName (k : Nat) := "q_eval_set_" ++ toString k

theorem evalSpan (k : Nat) : Span (evalName k) [evalName k] :=
  suffix "q_eval_set_" (by decide +kernel) k

theorem seed (k : Nat) (ev : Generator.Word) (h : Readable ev.ptr.value) :
    Printed ["let q_eval_set_" ++ toString k ++ " := " ++ wordKey ev]
      [ylet ("q_eval_set_" ++ toString k) (wordExpr ev)] := by
  exact (((evalSpan k).pre "let " (by decide +kernel)).join " := "
    (by decide +kernel) h.word).line (by
      simp only [evalName,String.toList_append,List.append_assoc]
      kernel_rfl) (by
      simp only [body,statement,ylet,Scope.Grammar.assign,List.append_nil]
      kernel_rfl)

theorem stage (n : Nat) (ev : Generator.Word) (h : Readable ev.ptr.value)
    (hn : n < 2^256) :
    Printed ["mstore(" ++ hashHex n ++ ", " ++ printPtr ev.ptr.value ++ ")"]
      [yexpr (yop Op.mstore [ylit n,ptrExpr ev.ptr])] := by
  exact ((((hashed hn).pre "mstore(" (by decide +kernel)).join ", "
    (by decide +kernel) h.print).post ")" (by decide +kernel)).line rfl (by
      simp only [body,statement,yexpr,yop,expression,Scope.Grammar.arguments,
        List.isEmpty_cons,List.isEmpty_nil,ite_false,Bool.false_eq_true,ite_true,
        List.append_nil,List.append_assoc]
      kernel_rfl)

theorem persist (n k : Nat) (hn : n < 2^256) :
    Printed ["mstore(add(Q_EVAL_SET_MPTR, " ++ hashHex n
      ++ "), q_eval_set_" ++ toString k ++ ")"]
      [mstoreAdd "Q_EVAL_SET_MPTR" n (yvar ("q_eval_set_" ++ toString k))] := by
  exact ((((hashed hn).pre "mstore(add(Q_EVAL_SET_MPTR, " (by decide +kernel)).join "), "
    (by decide +kernel) (evalSpan k)).post ")" (by decide +kernel)).line (by
      simp only [evalName,String.toList_append,List.append_assoc]
      kernel_rfl) (by kernel_rfl)

theorem folded (i k : Nat) (ev : Generator.Word) (h : Readable ev.ptr.value)
    (hi : i * wordBytes < 2^256) :
    Printed ["q_eval_set_" ++ toString k ++ " := addmod(q_eval_set_" ++ toString k
        ++ ", mulmod(" ++ wordKey ev ++ ", " ++
          ("mload(add(X1_POWERS_MPTR, " ++ hashHex (i * wordBytes) ++ "))") ++ ", r), r)"]
      [yset ("q_eval_set_" ++ toString k)
        (yop Op.addmod [yvar ("q_eval_set_" ++ toString k),
          yop Op.mulmod [wordExpr ev, x1Pow i, yvar "r"], yvar "r"])] := by
  exact (((((evalSpan k).join " := addmod(" (by decide +kernel) (evalSpan k)).join
    ", mulmod(" (by decide +kernel) h.word).join ", mload(add(X1_POWERS_MPTR, "
    (by decide +kernel) (hashed hi)).post ")), r), r)" (by decide +kernel)).line (by
      simp only [evalName,String.toList_append,List.append_assoc]
      kernel_rfl) (by
      simp only [body,statement,yset,yop,Scope.Grammar.assign,expression,Scope.Grammar.arguments,List.cons_append,List.nil_append,
        List.isEmpty_cons,List.isEmpty_nil,ite_false,Bool.false_eq_true,ite_true,
        List.append_nil,List.append_assoc]
      kernel_rfl)

theorem staged (k : Nat) (hk : k * wordBytes < 2^256) :
    Printed [if k == 0 then
        "    q_eval_set_0 := addmod(q_eval_set_0, mulmod(mload(mload(eval_p)), pow, r), r)"
      else
        "    q_eval_set_" ++ toString k ++ " := addmod(q_eval_set_" ++ toString k
          ++ ", mulmod(mload(mload(add(eval_p, " ++ hashHex (k * wordBytes)
          ++ "))), pow, r), r)"]
     [yset ("q_eval_set_" ++ toString k) (yop Op.addmod [yvar ("q_eval_set_" ++ toString k),
        yop Op.mulmod [yop Op.mload [yop Op.mload [if k == 0 then yvar "eval_p"
        else yop Op.add [yvar "eval_p", ylit (k * wordBytes)]]], yvar "pow", yvar "r"],
          yvar "r"])] := by
  split
  · rename_i e
    have := eq_of_beq e
    subst k
    exact literal (by decide +kernel)
  · exact (((((evalSpan k).pre "    " (by decide +kernel)).join " := addmod("
      (by decide +kernel) (evalSpan k)).join ", mulmod(mload(mload(add(eval_p, "
      (by decide +kernel) (hashed hk)).post "))), pow, r), r)" (by decide +kernel)).line (by
        simp only [evalName,String.toList_append,List.append_assoc]
        kernel_rfl) (by kernel_rfl)

#assert_axioms stage [propext, Classical.choice, Quot.sound] native []
#assert_axioms folded [propext, Classical.choice, Quot.sound] native []
#assert_axioms staged [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
