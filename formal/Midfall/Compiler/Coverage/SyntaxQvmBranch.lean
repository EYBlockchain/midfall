import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxQvmTyped
import Midfall.Compiler.Coverage.SyntaxQvmSelect

/-! The enabled arithmetic branches and callback writes inhabit a single resolved switch. -/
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

def basicTags : List U256 :=
  [tag tc.op.pushConst] ++
  [tag tc.op.pushMemLiteral] ++
  [tag tc.op.pushMemToken] ++
  [tag tc.op.pushMemTokenOffset] ++
  [tag tc.op.add] ++
  [tag tc.op.mul] ++
  [tag tc.op.neg]

def nativeTags : List U256 :=
  [tag tc.op.nativePermutation] ++
  [tag tc.op.nativeLookup]

def foldTags : List U256 :=
  [tag tc.op.foldMain] ++
  [tag tc.op.foldSelector]

theorem response_ok {ws : List Write} (h : Bounds c p) (hw : Writes.Valid (2^40) ws) :
    region 61 names branch (respond p ws) = true := by
  have ok : seq 60 names branch [boundary p] = true := by
    refine seq_of_shape (c := [boundary zero]) ?_ (by decide +kernel)
    simp only [boundary,yif,yexpr,yop,ylit,shape_cons,shape_nil,shapeStmt,reduced,
      List.map_cons,List.map_nil,lit_num h.stack]
    all_goals rfl
  apply good_all
  · exact writes_prototypes ws
  · rw [respond,show boundary p :: ws.map Write.emit =
      [boundary p] ++ ws.map Write.emit from rfl,seq_append,ok]
    exact typed_writes 60 names _ hw

theorem good_basic (h : Bounds c p) : Checked branch 61 (basic c p) basicTags := by
  unfold basic basicTags
  repeat' apply Checked.append
  · exact Checked.optional _ (pushConst_ok h) (by decide +kernel)
  · exact Checked.optional _ (pushMemLiteral_ok h) (by decide +kernel)
  · exact Checked.optional _ (pushMemToken_ok h) (by decide +kernel)
  · exact Checked.optional _ (pushMemTokenOffset_ok h) (by decide +kernel)
  · exact Checked.optional _ (add_ok h) (by decide +kernel)
  · exact Checked.optional _ (mul_ok h) (by decide +kernel)
  · exact Checked.optional _ (neg_ok h) (by decide +kernel)

theorem good_native (h : Bounds c p) (v : Valid a) :
    Checked branch 61 (callbacks p a) nativeTags := by
  unfold callbacks nativeTags
  apply Checked.append
  · exact Checked.optional _ (response_ok h v.permutation) (by decide +kernel)
  · exact Checked.optional _ (response_ok h v.lookup) (by decide +kernel)

theorem good_folds (h : Bounds c p) : Checked branch 61 (folds c p) foldTags := by
  unfold folds foldTags
  apply Checked.append
  · exact Checked.optional _ (foldMain_ok h) (by decide +kernel)
  · exact Checked.optional _ (foldSelector_ok h) (by decide +kernel)

theorem good_dispatch (e : Disabled p) (h : Bounds c p) (v : Valid a) :
    line (region 61 names) names branch (dispatch c p a) = true := by
  rw [dispatch,arms_eq _ _ e]
  exact (((good_basic h).append (good_native h v)).append (good_folds h)).switch_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem loop_checked {cs : Scope.Cases}
    (h : line (region 61 names) names branch (.switch (yvar "q_op") cs (some otherwise)) = true) :
    line (region 62 names) names ready
      (.forLoop [] (yop .lt [yvar "q_pc",yvar "q_end"]) []
        (qvmLoopPre ++ [.switch (yvar "q_op") cs (some otherwise)])) = true := by
  rw [line,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  apply good_all rfl
  rw [seq_append,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  rw [seq,spine,Bool.and_eq_true]
  exact ⟨h,rfl⟩

theorem loop_ok (e : Disabled p) (h : Bounds c p) (v : Valid a) :
    line (region 62 names) names ready (loop c p a) = true :=
  loop_checked (cs := arms c p a) (good_dispatch e h v)

#assert_axioms response_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms good_basic [propext, Classical.choice, Quot.sound] native []
#assert_axioms good_native [propext, Classical.choice, Quot.sound] native []
#assert_axioms good_folds [propext, Classical.choice, Quot.sound] native []
#assert_axioms good_dispatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms loop_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
