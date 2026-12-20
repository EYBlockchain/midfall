import Midfall.Compiler.Coverage.SyntaxTraceScript

/-! Join both outcomes of a dynamic guard while retaining exact untouched values. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access
open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

open Direct (num word)
variable {a c f g t : E} {u w : Value} {p q i j z : Nat}
  {post : Vars → Heap → Prop} {ePost : Values → Heap → Prop}


variable {zs : Vars} {after : Vars → Heap → Prop}

theorem join_prefix (hh : joinVars xs ys = some zs) (vs : Vars) :
    joinVars (vs ++ xs) (vs ++ ys) = some (vs ++ zs) := by
  induction vs with
  | nil => exact hh
  | cons h t ih =>
    obtain ⟨x,v⟩ := h
    simp [joinVars,ih]

theorem join_self (xs : Vars) : joinVars xs xs = some xs := by
  simpa only [List.append_nil] using join_prefix (xs := []) (ys := []) (zs := []) rfl xs

theorem join_set (xs : Vars) (x : String) (v : Value) :
    ∃ w, joinVars xs (Permissions.set xs x v) = some (Permissions.set xs x w) := by
  induction xs with
  | nil => exact ⟨v,rfl⟩
  | cons h ys ih =>
    obtain ⟨y,u⟩ := h
    by_cases hy : y = x
    · subst y
      exact ⟨if u = v then u else .unknown,by simp [Permissions.set,joinVars,join_self]⟩
    · obtain ⟨w,hw⟩ := ih
      exact ⟨w,by simp [Permissions.set,hy,joinVars,hw]⟩

theorem active_set (hh : Keys.Active xs) (u : Value) :
    Keys.Active (Permissions.set xs "success" u) := by
  obtain ⟨v,hv⟩ := get_of_key hh.2
  exact ⟨(Trace.set_info hv u "r").trans hh.1,by rw [keys_set]; exact hh.2⟩

theorem Exec.conditional (he : Atom key lim fs xs h e .unknown d)
    (hb : Exec key lim fs xs h (.block b) after d) (hp : post xs h)
    (hj : ∀ ys k, after ys k → ∃ zs, joinVars xs ys = some zs ∧ post zs (meet h k)) :
    Exec key lim fs xs h (.cond e b) post (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [stage_succ]
    simp only [stage,evalStmt]
    apply (he n (by omega)).bind
    rintro _ m ⟨rfl,hm⟩
    subst m
    dsimp only [onTrue,Permissions.test]
    rcases hb n (by omega) with ht|⟨ys,k,ht,hk⟩
    · rw [ht]
      exact .inr ⟨xs,h,rfl,hp⟩
    · obtain ⟨zs,hz,hp'⟩ := hj _ _ hk
      rw [ht]
      refine .inr ⟨zs,meet h k,?_,hp'⟩
      simp [join,done,merge,hz,joinReturns]

#assert_axioms join_prefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms join_self [propext, Classical.choice, Quot.sound] native []
#assert_axioms join_set [propext, Classical.choice, Quot.sound] native []
#assert_axioms active_set [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.conditional [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
