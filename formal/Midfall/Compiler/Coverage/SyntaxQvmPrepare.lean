import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxQvmEnv
import Midfall.Compiler.Coverage.SyntaxChunks

/-! The VM prologue and optional selector loops introduce exactly the registers used by dispatch. -/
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

theorem init_ok (h : Bounds c p) : seq 62 names root (init p) = true := by
  refine seq_of_shape (c := init zero) ?_ (by decide +kernel)
  simp only [init,ylet,yexpr,yop,ylit,shape_cons,shape_nil,shapeStmt,
    reduced,Option.map_some,List.map_cons,List.map_nil,lit_num h.first,
    lit_num h.next,lit_num h.acc]
  all_goals rfl

theorem registers_ok (h : Bounds c p) : seq 62 names prepared (registers p) = true := by
  refine seq_of_shape (c := registers zero) ?_ (by decide +kernel)
  simp only [registers,ylet,yop,ylit,shape_cons,shape_nil,shapeStmt,
    reduced,Option.map_some,List.map_cons,List.map_nil,lit_num h.len,lit_num h.stack]
  all_goals rfl

theorem clear_ok {n : Nat} (h : n*32 < 2^256) :
    seq 62 names prepared [clear n] = true := by
  refine seq_of_shape (c := [clear 0]) ?_ (by decide +kernel)
  simp only [clear,yfor,ylet,yset,yexpr,yop,ylit,shape_cons,shape_nil,shapeStmt,
    reduced,Option.map_some,List.map_cons,List.map_nil,lit_num h]
  all_goals rfl

theorem tabulate_ok (h : Bounds c p) :
    seq 62 names prepared [tabulate p.selectorMaxPower p.selectorPowerMptr] = true := by
  refine seq_of_shape (c := [tabulate 0 0]) ?_ (by decide +kernel)
  simp only [tabulate,yblock,yfor,ylet,yset,yexpr,yop,ylit,shape_cons,shape_nil,shapeStmt,
    reduced,Option.map_some,List.map_cons,List.map_nil,lit_num h.max,lit_num h.powers]
  all_goals rfl

theorem setup_ok (h : Bounds c p) :
    seq 62 names prepared (selectorSetup c p) = true := by
  unfold selectorSetup
  dsimp only
  split
  · rw [seq_append]
    refine Bool.and_eq_true_iff.mpr ⟨clear_ok h.selector,?_⟩
    split
    · exact tabulate_ok h
    · rfl
  · rfl

theorem setup_after (c : PartialCtx) (p : QuotientProgram) :
    prepared.afterAll (selectorSetup c p) = prepared := by
  unfold selectorSetup
  dsimp only
  split_ifs <;> rfl

theorem setup_prototypes (c : PartialCtx) (p : QuotientProgram) :
    prototypes (selectorSetup c p) = [] := by
  unfold selectorSetup
  dsimp only
  split_ifs <;> rfl

theorem prologue_ok (e : Match c a) (h : Bounds c p) :
    seq 62 names root (qvmPrologue c p templateConstantsDefault.quotientVm) = true := by
  rw [prologue e,List.append_assoc,seq_append,init_ok h,Bool.true_and]
  change seq 62 names prepared _ = _
  rw [seq_append,setup_ok h,Bool.true_and,setup_after]
  exact registers_ok h

theorem prologue_after (e : Match c a) (p : QuotientProgram) :
    root.afterAll (qvmPrologue c p templateConstantsDefault.quotientVm) = ready := by
  rw [prologue e,afterAll_append,afterAll_append]
  change (prepared.afterAll _).afterAll _ = _
  rw [setup_after]
  rfl

theorem prologue_prototypes (e : Match c a) (p : QuotientProgram) :
    prototypes (qvmPrologue c p templateConstantsDefault.quotientVm) = [] := by
  rw [prologue e,prototypes_append,prototypes_append,setup_prototypes]
  rfl

#assert_axioms init_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms registers_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms clear_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms tabulate_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms setup_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms setup_after [propext, Classical.choice, Quot.sound] native []
#assert_axioms setup_prototypes [propext, Classical.choice, Quot.sound] native []
#assert_axioms prologue_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms prologue_after [propext, Classical.choice, Quot.sound] native []
#assert_axioms prologue_prototypes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
