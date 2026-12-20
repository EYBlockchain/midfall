import Midfall.Compiler.Coverage.Flow.AccessSuffixJoin

/-! Simultaneous induction over statement, sequence and loop continuations at each fuel depth. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Syntax.Access

open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys zs : Vars} {h k : Heap} {v : Value} {vs : Values}
  {e : E} {s : S} {b : Body} {post : Vars → Heap → Prop}
  {z : Result Vars} {a : Result α} {en : Engine}

structure SuffixEngine (en : Engine) : Prop where
  stmt : ∀ fs xs h s, Suffix xs (en.stmt fs xs h s)
  stmts : ∀ fs xs h b, Suffix xs (en.stmts fs xs h b)
  loop : ∀ fs xs h c p b, Suffix xs (en.loop fs xs h c p b)

theorem SuffixEngine.stepStmt (ih : SuffixEngine en) (fs : Funs) (xs : Vars) (h : Heap) (s : S) :
    Suffix xs (evalStmt en fs xs h s) := by
  cases s with
  | funDef => exact Suffix.same rfl
  | block => exact (ih.stmts _ _ _ _).restored
  | letDecl ns e =>
    cases e with
    | none => exact Suffix.prefix _
    | some e =>
      rw [evalStmt]
      exact Suffix.follow (fun _ _ => Suffix.prefix _)
  | assign =>
    rw [evalStmt]
    exact Suffix.follow (fun _ _ => Suffix.same (keys_setMany ..))
  | exprStmt =>
    rw [evalStmt]
    exact Suffix.follow (fun _ _ => Suffix.same rfl)
  | cond =>
    rw [evalStmt]
    apply Suffix.follow
    intro vs k
    split
    · exact Suffix.branch (ih.stmt _ _ _ _)
    · exact Suffix.no
  | «switch» =>
    rw [evalStmt]
    apply Suffix.follow
    intro vs k
    split
    · exact ih.stmt _ _ _ _
    · exact Suffix.no
  | forLoop =>
    rw [evalStmt]
    exact Suffix.restored ((ih.stmts _ _ _ _).chain fun _ _ => ih.loop _ _ _ _ _ _)
  | «leave» => intro ys k hh; cases hh
  | «continue» | «break» => exact Suffix.no

theorem SuffixEngine.stepStmts (ih : SuffixEngine en) (fs : Funs) (xs : Vars) (h : Heap) (b : Body) :
    Suffix xs (evalStmts en fs xs h b) := by
  cases b with
  | nil => exact Suffix.same rfl
  | cons =>
    rw [evalStmts]
    exact (ih.stmt _ _ _ _).chain (fun _ _ => ih.stmts _ _ _ _)

theorem SuffixEngine.stepLoop (ih : SuffixEngine en) (fs : Funs) (xs : Vars) (h : Heap)
    (c : E) (p b : Body) : Suffix xs (evalLoop en fs xs h c p b) := by
  rw [evalLoop]
  apply Suffix.follow
  intro vs k
  split
  · split
    · exact Suffix.same rfl
    · exact (ih.stmt _ _ _ _).chain fun _ _ => (ih.stmt _ _ _ _).chain fun _ _ => ih.loop _ _ _ _ _ _
  · exact Suffix.no

theorem suffix_engine (key : Option (List UInt8)) (lim n : Nat) :
    SuffixEngine (engine key lim n) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ _ _ => Suffix.no,fun _ _ _ _ => Suffix.no,fun _ _ _ _ _ _ => Suffix.no⟩
  | succ n ih =>
    rw [stage_succ]
    exact ⟨ih.stepStmt,ih.stepStmts,ih.stepLoop⟩

#assert_axioms SuffixEngine.stepStmt [propext, Classical.choice, Quot.sound] native []
#assert_axioms SuffixEngine.stepStmts [propext, Classical.choice, Quot.sound] native []
#assert_axioms SuffixEngine.stepLoop [propext, Classical.choice, Quot.sound] native []
#assert_axioms suffix_engine [propext, Classical.choice, Quot.sound] native []
end Midfall.CheckedGenerator.Coverage.Syntax.Access
