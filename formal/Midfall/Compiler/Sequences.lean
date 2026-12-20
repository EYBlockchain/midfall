import YulSemantics.BigStep
import Midfall.Tools.Done

/-! Progress-side composition for the open Yul semantics. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Sequence

open YulSemantics

variable {D : Dialect} [DecidableEq D.Value] {f : FunEnv D}
  {V W U : VEnv D} {s t u : D.State} {o : Outcome}
  {a b : Block D.Op} {e : Stmt D.Op}

theorem append (ha : ExecStmts D f V s a W t .normal) (hb : ExecStmts D f W t b U u o) :
    ExecStmts D f V s (a ++ b) U u o := by
  induction a generalizing V s with
  | nil => cases ha; exact hb
  | cons x xs ih =>
    cases ha with
    | seqCons h k => exact Step.seqCons h (ih k)
    | seqStop _ h => exact False.elim (h rfl)

theorem stop (ha : ExecStmts D f V s a W t o) (hne : o ≠ .normal) (b : Block D.Op) :
    ExecStmts D f V s (a ++ b) W t o := by
  induction a generalizing V s with
  | nil => cases ha; exact False.elim (hne rfl)
  | cons x xs ih =>
    cases ha with
    | seqCons h k => exact Step.seqCons h (ih k)
    | seqStop h hn => exact Step.seqStop h hn

theorem singleton (h : ExecStmts D f V s [e] W t o) : ExecStmt D f V s e W t o := by
  cases h with
  | seqCons h k => cases k; exact h
  | seqStop h _ => exact h

theorem cons (h : ExecStmt D f V s e W t o) : ExecStmts D f V s [e] W t o := by
  by_cases hn : o = .normal
  · subst o; exact Step.seqCons h Step.seqNil
  · exact Step.seqStop h hn

theorem scope (h : ExecStmts D (hoist D a :: f) V s a W t o) (hr : restore V W = U) :
    ExecStmt D f V s (.block a) U t o := by
  subst U
  exact Step.block h

#assert_axioms append [propext, Classical.choice, Quot.sound] native []
#assert_axioms stop [propext, Classical.choice, Quot.sound] native []
#assert_axioms singleton [propext, Classical.choice, Quot.sound] native []
#assert_axioms scope [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Sequence
