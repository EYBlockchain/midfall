import Midfall.Compiler.Coverage.Flow.PcsPrintSlot

/-! Both evaluation strategies share the power-of-two offset bounds. -/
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

theorem evalComment (i m c : Nat) :
    Printed ["// q_eval_set[" ++ toString i ++ "]: " ++ toString m
        ++ " evaluation term(s), " ++ toString c
        ++ " commitment term(s)"] [] := by
  refine comment (cs := " q_eval_set[".toList ++ (toString i).toList ++ "]: ".toList ++
    (toString m).toList ++ " evaluation term(s), ".toList ++ (toString c).toList ++
    " commitment term(s)".toList) ?_ ?_
  · refine ((((((show Comment " q_eval_set[".toList by decide).append (Comment.decimal i)).append
      (by decide)).append (Comment.decimal m)).append (by decide)).append (Comment.decimal c)).append (by decide)
  · simp only [String.toList_append,List.append_assoc]; kernel_rfl

theorem evalRollComment (i m c : Nat) :
    Printed ["// q_eval_set[" ++ toString i ++ "]: " ++ toString m
        ++ " evaluation term(s), " ++ toString c
        ++ " commitment term(s) (rolled, m>=" ++ toString qEvalRollThreshold ++ ")",
        "// stage per-(commit, rotation) eval source addresses"] [] := by
  refine skip (comment (cs := " q_eval_set[".toList ++ (toString i).toList ++ "]: ".toList ++
    (toString m).toList ++ " evaluation term(s), ".toList ++ (toString c).toList ++
    " commitment term(s) (rolled, m>=".toList ++ (toString qEvalRollThreshold).toList ++
    ")".toList) ?_ ?_) (literal (by decide +kernel))
  · refine ((((((((show Comment " q_eval_set[".toList by decide).append (Comment.decimal i)).append
      (by decide)).append (Comment.decimal m)).append (by decide)).append (Comment.decimal c)).append
      (by decide)).append (Comment.decimal _)).append (by decide)
  · simp only [String.toList_append,List.append_assoc]; kernel_rfl

theorem rolled (p m n : Nat) (hp : p ≤ 2^240) (hm : m ≤ 2^64) (hn : n ≤ 2^64) :
    Printed (["let pow_p := add(X1_POWERS_MPTR, " ++ hashHex wordBytes ++ ")",
          "let eval_p := add(" ++ hashHex p ++ ", " ++ hashHex (n * wordBytes) ++ ")",
          "for { let i := 1 } lt(i, " ++ hashHex m ++ ") { i := add(i, 1) } {",
          "    let pow := mload(pow_p)"] ++ ((List.range n).map fun k =>
      if k == 0 then
        "    q_eval_set_0 := addmod(q_eval_set_0, mulmod(mload(mload(eval_p)), pow, r), r)"
      else
        "    q_eval_set_" ++ toString k ++ " := addmod(q_eval_set_" ++ toString k
          ++ ", mulmod(mload(mload(add(eval_p, " ++ hashHex (k * wordBytes)
          ++ "))), pow, r), r)") ++
      ["    pow_p := add(pow_p, " ++ hashHex wordBytes ++ ")",
       "    eval_p := add(eval_p, " ++ hashHex (n * wordBytes) ++ ")", "}"])
       [ ylet "pow_p" (yop Op.add [yvar "X1_POWERS_MPTR", ylit wordBytes])
       , ylet "eval_p" (yop Op.add [ylit p, ylit (n * wordBytes)])
       , yfor [ylet "i" (ylit 1)] (yop Op.lt [yvar "i", ylit m])
           [yset "i" (yop Op.add [yvar "i", ylit 1])]
           ([ ylet "pow" (yop Op.mload [yvar "pow_p"]) ] ++ ((List.range n).map fun k =>
             let tgt := "q_eval_set_" ++ toString k
             let srcEval := if k == 0 then yvar "eval_p"
               else yop Op.add [yvar "eval_p", ylit (k * wordBytes)]
             yset tgt (yop Op.addmod [yvar tgt,
               yop Op.mulmod [yop Op.mload [yop Op.mload [srcEval]], yvar "pow", yvar "r"],
                 yvar "r"]))
             ++ [ yset "pow_p" (yop Op.add [yvar "pow_p", ylit wordBytes])
                , yset "eval_p" (yop Op.add [yvar "eval_p", ylit (n * wordBytes)]) ]) ] := by
  have hw : n * wordBytes < 2^256 := by change n * 32 < _; omega
  have ph : p < 2^256 := by omega
  have mh : m < 2^256 := by omega
  simp only [List.cons_append,List.nil_append]
  refine consOf (by decide +kernel) (cons ?_ ?_)
  · exact ((((hashed ph).pre "let eval_p := add(" (by decide +kernel)).join ", "
      (by decide +kernel) (hashed hw)).post ")" (by decide +kernel)).line rfl (by kernel_rfl)
  rw [show ["    pow_p := add(pow_p, " ++ hashHex wordBytes ++ ")",
    "    eval_p := add(eval_p, " ++ hashHex (n * wordBytes) ++ ")", "}"] =
    ["    pow_p := add(pow_p, " ++ hashHex wordBytes ++ ")",
    "    eval_p := add(eval_p, " ++ hashHex (n * wordBytes) ++ ")"] ++ ["}"] by rfl,
    ← List.append_assoc]
  refine loop ?_ (consOf (by decide +kernel) (Printed.append ?_ (consOf (by decide +kernel) ?_)))
  · exact (((hashed mh).pre "for { let i := 1 } lt(i, " (by decide +kernel)).post
      ") { i := add(i, 1) } {" (by decide +kernel)).header rfl (by kernel_rfl)
  · apply mapped
    exact fun k hk => staged k (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (List.mem_range.mp hk) (by decide)) hw.le)
  · exact (((hashed hw).pre "    eval_p := add(eval_p, " (by decide +kernel)).post
      ")" (by decide +kernel)).line rfl (by kernel_rfl)

#assert_axioms rolled [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
