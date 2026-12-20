import Midfall.Compiler.Coverage.Flow.AccessSuffix

/-! An unknown branch joins by position and retains the incoming names. -/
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

theorem joined_keys (he : joinVars xs ys = some zs) : keys zs = keys xs := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => cases he; rfl
    | cons => contradiction
  | cons p xs ih =>
    cases ys with
    | nil => contradiction
    | cons q ys =>
      rcases p with ⟨x,v⟩
      rcases q with ⟨y,w⟩
      by_cases hn : x = y
      · subst y
        cases hh : joinVars xs ys with
        | none => simp [joinVars,hh] at he
        | some us =>
          simp [joinVars,hh] at he
          subst zs
          exact congrArg (x :: ·) (ih hh)
      · simp [joinVars,hn] at he

theorem Suffix.merged : Suffix xs (join (done xs h) z) := by
  intro ys k he
  cases z with
  | none => simp [join,done] at he
  | some f =>
    rcases f with ⟨more,ret⟩
    cases more with
    | none =>
      simp [join,done,merge] at he
      obtain ⟨⟨rfl,_⟩,_⟩ := he
      exact ⟨[],rfl⟩
    | some p =>
      rcases p with ⟨zs,m⟩
      cases hh : joinVars xs zs with
      | none => simp [join,done,merge,hh] at he
      | some us =>
        simp [join,done,merge,hh] at he
        obtain ⟨⟨rfl,_⟩,_⟩ := he
        exact ⟨[],joined_keys hh⟩

theorem Suffix.branch {f : Unit → Result Vars} (hf : Suffix xs (f ())) :
    Suffix xs (onTrue v xs h f) := by
  unfold onTrue
  cases Permissions.test v with
  | none => exact Suffix.merged
  | some b =>
    cases b with
    | false => exact Suffix.same rfl
    | true => exact hf

#assert_axioms joined_keys [propext, Classical.choice, Quot.sound] native []
#assert_axioms Suffix.merged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Suffix.branch [propext, Classical.choice, Quot.sound] native []
end Midfall.CheckedGenerator.Coverage.Syntax.Access
