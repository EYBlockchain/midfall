import Midfall.Compiler.Coverage.SyntaxSteps

/-! Restoring the outer bindings after a block and keeping variable names at a join. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access

open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

theorem get_cons (x y : String) (v : Value) (xs : Vars) :
    get ((y,v)::xs) x = if y = x then some v else get xs x := by
  by_cases h : y = x <;> simp [Permissions.get,h]

theorem get_of_key (hx : x ∈ keys xs) : ∃ v, get xs x = some v := by
  induction xs with
  | nil => cases hx
  | cons p xs ih =>
    rcases p with ⟨u,v⟩
    change x ∈ u :: keys xs at hx
    rw [get_cons]
    split
    · exact ⟨v,rfl⟩
    · exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm ‹u ≠ x›))

theorem keys_set (xs : Vars) (x : String) (v : Value) : keys (set xs x v) = keys xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨y,w⟩
    rw [Permissions.set]
    split
    · subst y; rfl
    · exact congrArg (y :: ·) ih

theorem keys_setMany (xs : Vars) (ns : Names) (vs : Values) :
    keys (setMany xs ns vs) = keys xs := by
  unfold setMany
  induction ns.zip vs generalizing xs with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons,ih,keys_set]

theorem keys_append (xs ys : Vars) : keys (xs ++ ys) = keys xs ++ keys ys := List.map_append

theorem keys_restore {zs : Names} (hk : keys ys = zs ++ keys xs) :
    keys (restore xs ys) = keys xs := by
  have hsize : ys.length = zs.length + xs.length := by
    simpa [keys] using congrArg List.length hk
  unfold restore
  rw [hsize,Nat.add_sub_cancel]
  change (ys.drop zs.length).map Prod.fst = _
  rw [List.map_drop]
  change (keys ys).drop zs.length = _
  rw [hk,List.drop_left]

theorem join_keys (hk : keys xs = keys ys) :
    ∃ zs, joinVars xs ys = some zs ∧ keys zs = keys xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons => contradiction
  | cons p xs ih =>
    cases ys with
    | nil => contradiction
    | cons q ys =>
      rcases p with ⟨x,v⟩
      rcases q with ⟨y,w⟩
      obtain ⟨rfl,heq⟩ := List.cons.inj (show x :: keys xs = y :: keys ys from hk)
      obtain ⟨zs,hz,he⟩ := ih heq
      refine ⟨(x,if v = w then v else .unknown)::zs,?_,congrArg (x :: ·) he⟩
      simp [joinVars,hz]

theorem on_true {f : Unit → Result Vars} (v : Value) (h₀ : Finishes (f ()) (Same xs)) :
    Finishes (onTrue v xs h f) (Same xs) := by
  unfold onTrue
  cases test v with
  | some t =>
    cases t
    · exact .inr ⟨_,_,rfl,rfl⟩
    · exact h₀
  | none =>
    rcases h₀ with he | ⟨ys,k,he,hk⟩
    · rw [he]; exact .inr ⟨xs,h,rfl,rfl⟩
    · obtain ⟨zs,hz,hzk⟩ := join_keys (xs := xs) (ys := ys) (Eq.symm hk)
      rw [he]
      refine .inr ⟨zs,meet h k,?_,hzk⟩
      simp [join,done,merge,hz,joinReturns]

theorem block {zs : Names} (hr : Runs key lim (YulSemantics.hoist evm b :: fs) xs h b
    (fun ys _ => keys ys = zs ++ keys xs) d) :
    ∀ n, d+1 ≤ n → Finishes ((engine key lim n).stmt fs xs h (.block b)) (Same xs) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    change Finishes (trim xs ((engine key lim n).stmts _ _ _ _)) _
    unfold trim
    apply (hr n (by omega)).bind
    intro ys k hy
    exact .inr ⟨_,_,rfl,keys_restore hy⟩

#assert_axioms keys_setMany [] native []
#assert_axioms keys_restore [propext] native []
#assert_axioms join_keys [propext, Quot.sound] native []
#assert_axioms on_true [propext, Quot.sound] native []
#assert_axioms block [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
