import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxQvmCases

/-! The memory-token switches select from the legal read constants. -/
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

def selected (off : Bool) := branch.afterAll (selectPre off)

def memTags : List U256 :=
  [tag tc.mem.l0] ++
  [tag tc.mem.lLast] ++
  [tag tc.mem.lBlind] ++
  [tag tc.mem.beta] ++
  [tag tc.mem.gamma] ++
  [tag tc.mem.x] ++
  [tag tc.mem.theta] ++
  [tag tc.mem.trashChallenge] ++
  [tag tc.mem.instanceEval]

theorem checkedAddresses (p : QuotientProgram) (off : Bool) :
    Checked (selected off) 60 (addresses p off) memTags := by
  unfold addresses memTags
  repeat' apply Checked.append
  all_goals apply Checked.optional
  all_goals cases off <;> decide +kernel

theorem selected_ok (p : QuotientProgram) (off : Bool) :
    line (region 60 names) names (selected off) (selectMem p off) = true := by
  exact (checkedAddresses p off).switch_ok (by decide +kernel)
    (by cases off <;> decide +kernel) (by cases off <;> decide +kernel)

theorem selectPost_ok (h : Bounds c p) (off : Bool) :
    seq 60 names (selected off) (selectPost p) = true := by
  refine seq_of_shape (c := selectPost zero) ?_ ?_
  · simp only [selectPost,yexpr,yif,yset,yop,ylit,shape_cons,shape_nil,shapeStmt,
      reduced,List.map_cons,List.map_nil,lit_num h.top]
    all_goals rfl
  · cases off <;> decide +kernel

theorem memory_ok (h : Bounds c p) (off : Bool) :
    region 61 names branch
      (selectPre off ++ [selectMem p off] ++ selectPost p) = true := by
  apply good_all
  · cases off <;> rfl
  · rw [List.append_assoc,seq_append]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by cases off <;> decide +kernel,?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨selected_ok p off,selectPost_ok h off⟩

theorem pushMemToken_ok (h : Bounds c p) :
    region 61 names branch (qArmBodyPushMemToken c p tc) = true := by
  rw [token_false]
  exact memory_ok h _

theorem pushMemTokenOffset_ok (h : Bounds c p) :
    region 61 names branch (qArmBodyPushMemTokenOffset c p tc) = true := by
  rw [token_true]
  exact memory_ok h _

#assert_axioms checkedAddresses [propext, Classical.choice, Quot.sound] native []
#assert_axioms selected_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms selectPost_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms memory_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms pushMemToken_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms pushMemTokenOffset_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
