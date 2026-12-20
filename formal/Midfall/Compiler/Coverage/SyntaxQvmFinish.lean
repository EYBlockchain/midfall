import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxQvmEnv
import Midfall.Compiler.Coverage.SyntaxChunks

/-! Post-dispatch typing for arbitrary families and selector tail lengths. -/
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

def tails (c : PartialCtx) (p : QuotientProgram) :=
  if c.simpleSelectorCols.length > 0 then p.selectorTailUpdates.map (update p) else []

theorem tests_ok (h : Bounds c p) : seq 62 names ready (tests p) = true := by
  refine seq_of_shape (c := tests zero) ?_ (by decide +kernel)
  simp only [tests,yexpr,yif,yop,ylit,shape_cons,shape_nil,shapeStmt,
    reduced,List.map_cons,List.map_nil,lit_num h.stack]
  all_goals rfl

theorem finish_ok (h : Bounds c p) : seq 62 names ready (finish p) = true := by
  refine seq_of_shape (c := finish zero) ?_ (by decide +kernel)
  simp only [finish,ylet,yexpr,yop,ylit,shape_cons,shape_nil,shapeStmt,reduced,
    Option.map_some,List.map_cons,List.map_nil,lit_num h.acc]
  all_goals rfl

theorem update_ok (h : Bounds c p) (u : QuotientSelectorTail) (hu : u ∈ p.selectorTailUpdates) :
    seq 62 names ready [update p u] = true := by
  refine seq_of_shape (c := [update zero ⟨0,0⟩]) ?_ (by decide +kernel)
  simp only [update,yblock,ylet,yexpr,yop,ylit,shape_cons,shape_nil,shapeStmt,reduced,
    Option.map_some,List.map_cons,List.map_nil,lit_num h.powers,
    lit_num (h.tails u hu).1,lit_num (h.tails u hu).2]
  all_goals rfl

theorem tails_ok (h : Bounds c p) : seq 62 names ready (tails c p) = true := by
  unfold tails
  split
  · suffices ∀ xs : List QuotientSelectorTail, xs ⊆ p.selectorTailUpdates →
        seq 62 names ready (xs.map (update p)) = true from this _ (List.Subset.refl _)
    intro xs
    induction xs with
    | nil => intro; rfl
    | cons u us ih =>
      intro hs
      change seq 62 names ready ([update p u] ++ us.map (update p)) = _
      rw [seq_append,update_ok h u (hs List.mem_cons_self),Bool.true_and]
      exact ih (List.Subset.trans (List.subset_cons_of_subset _ (List.Subset.refl _)) hs)
  · rfl

theorem tails_shape (c : PartialCtx) (p : QuotientProgram) :
    prototypes (tails c p) = [] ∧ ready.afterAll (tails c p) = ready := by
  unfold tails
  split
  · induction p.selectorTailUpdates with
    | nil => exact ⟨rfl,rfl⟩
    | cons _ _ ih => exact ih
  · exact ⟨rfl,rfl⟩

theorem suffix_ok (h : Bounds c p) (v : Valid a) : seq 62 names ready (suffix c p a) = true := by
  change seq 62 names ready
    (tests p ++ a.trash.map Write.emit ++ tails c p ++ finish p) = _
  rw [List.append_assoc,List.append_assoc,seq_append,tests_ok h,Bool.true_and]
  change seq 62 names ready _ = _
  rw [seq_append,typed_writes _ _ _ v.trash,Bool.true_and,writes_after,seq_append,
    tails_ok h,Bool.true_and,(tails_shape c p).2,finish_ok h]

theorem suffix_prototypes (c : PartialCtx) (p : QuotientProgram) (a : Replies) :
    prototypes (suffix c p a) = [] := by
  change prototypes (tests p ++ a.trash.map Write.emit ++ tails c p ++ finish p) = []
  rw [prototypes_append,prototypes_append,prototypes_append,writes_prototypes,(tails_shape c p).1]
  rfl

#assert_axioms tests_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms finish_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms update_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms tails_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms tails_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms suffix_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms suffix_prototypes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
