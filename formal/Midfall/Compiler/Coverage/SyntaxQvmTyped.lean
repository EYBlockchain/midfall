import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxQvmEnv

/-! Typing of non-callback opcode templates is invariant under bounded numeric substitution. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Qvm

open Midfall Midfall.Generator Midfall.Lowering
open GenAst PlanNew
open Direct (Write)
open Source (Body Toks)
open YulSemantics (Stmt Literal)
open YulSemantics.EVM

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

open Scope.Grammar (body statement expression braces)
open Backend
open Backend.Lex (Chars)

variable {c : PartialCtx} {p : QuotientProgram} {a : Replies}

open Scope (Ctx Cases Names Prototypes prototypes LiteralOK Labels expressionAllowance)
open Typing

theorem pushConst_ok (h : Bounds c p) :
    region 61 names branch (qArmBodyPushConst c p tc) = true := by
  refine region_of_shape (c := qArmBodyPushConst c zero tc) ?_ ?_
  · simp only [qArmBodyPushConst,ylet,yexpr,yif,yset,yop,ylit,shape_cons,shape_nil,shapeStmt,
      reduced,Option.map_some,List.map_cons,List.map_nil,lit_num h.slots,lit_num h.top]
    all_goals rfl
  · delta qArmBodyPushConst
    decide +kernel

theorem pushMemLiteral_ok (h : Bounds c p) :
    region 61 names branch (qArmBodyPushMemLiteral c p tc) = true := by
  refine region_of_shape (c := qArmBodyPushMemLiteral c zero tc) ?_ ?_
  · simp only [qArmBodyPushMemLiteral,ylet,yexpr,yif,yset,yop,ylit,shape_cons,shape_nil,shapeStmt,
      reduced,Option.map_some,List.map_cons,List.map_nil,lit_num h.top]
    all_goals rfl
  · delta qArmBodyPushMemLiteral
    decide +kernel

theorem add_ok (h : Bounds c p) :
    region 61 names branch (qArmBodyAdd c p tc) = true := by
  refine region_of_shape (c := qArmBodyAdd c zero tc) ?_ ?_
  · simp only [qArmBodyAdd,yexpr,yif,yset,yop,ylit,shape_cons,shape_nil,shapeStmt,
      reduced,List.map_cons,List.map_nil,lit_num h.stack]
    all_goals rfl
  · delta qArmBodyAdd
    decide +kernel

theorem mul_ok (h : Bounds c p) :
    region 61 names branch (qArmBodyMul c p tc) = true := by
  refine region_of_shape (c := qArmBodyMul c zero tc) ?_ ?_
  · simp only [qArmBodyMul,yexpr,yif,yset,yop,ylit,shape_cons,shape_nil,shapeStmt,
      reduced,List.map_cons,List.map_nil,lit_num h.stack]
    all_goals rfl
  · delta qArmBodyMul
    decide +kernel

theorem neg_ok (_h : Bounds c p) :
    region 61 names branch (qArmBodyNeg c p tc) = true := by
  refine region_of_shape (c := qArmBodyNeg c zero tc) ?_ ?_
  · rfl
  · delta qArmBodyNeg
    decide +kernel

theorem foldMain_ok (h : Bounds c p) :
    region 61 names branch (qArmBodyFoldMain c p tc) = true := by
  refine region_of_shape (c := qArmBodyFoldMain c zero tc) ?_ ?_
  · simp only [qArmBodyFoldMain,ylet,yexpr,yif,yset,yop,ylit,shape_cons,shape_nil,shapeStmt,
      reduced,Option.map_some,List.map_cons,List.map_nil,lit_num h.acc,lit_num h.stack]
    all_goals rfl
  · delta qArmBodyFoldMain
    decide +kernel

theorem foldSelector_ok (h : Bounds c p) :
    region 61 names branch (qArmBodyFoldSelector c p tc) = true := by
  refine region_of_shape (c := qArmBodyFoldSelector c zero tc) ?_ ?_
  · simp only [qArmBodyFoldSelector,ylet,yexpr,yif,yset,yop,ylit,shape_cons,shape_nil,shapeStmt,
      reduced,Option.map_some,List.map_cons,List.map_nil,lit_num h.acc,lit_num h.stack,lit_num h.count,lit_num h.powers,lit_num (below_max h)]
    all_goals rfl
  · delta qArmBodyFoldSelector
    decide +kernel

#assert_axioms pushConst_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms pushMemLiteral_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms add_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms mul_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms neg_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms foldMain_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms foldSelector_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
