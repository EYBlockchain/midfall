import Midfall.Compiler.Coverage.Flow.AccessMoves

/-! The accumulator batch pointer survives conditional precompile calls and merged success branches. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open YulSemantics (hoist)
open Permissions Syntax.Access
open Direct (num word)

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

namespace ClosingAccess

variable {key : Option (List UInt8)} {fs parent : Funs} {xs ys : Vars} {h k : Heap}
    {x : String} {a c e : E} {b whole : Body} {v u : Value} {p q i j n m d : Nat}
    {post : Vars → Heap → Prop} {l : Final.Layout} {z : Batch.Layout}
    {plan : Vm.Plan}

def Held (xs ys : Vars) (_ : Heap) : Prop :=
  keys ys = keys xs ∧ get ys "batch_ptr" = get xs "batch_ptr"

theorem Held.refl : Held xs xs h := ⟨rfl,rfl⟩

theorem Held.trans {zs : Vars} (a : Held xs ys h) (b : Held ys zs k) :
    Held xs zs k := ⟨b.1.trans a.1,b.2.trans a.2⟩

theorem Held.restore (a : Held xs ys h) : Held xs (Permissions.restore xs ys) h := by
  have he : ys.length = xs.length := by simpa [keys] using congrArg List.length a.1
  rwa [Permissions.restore,he,Nat.sub_self,List.drop_zero]

theorem Held.set (hx : x ≠ "batch_ptr") : Held xs (Permissions.set xs x v) h := by
  refine ⟨keys_set ..,?_⟩
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨y,u⟩ := p
    rw [Permissions.set]
    split
    · subst y; simp only [get_cons,hx,ite_false]
    · simp only [get_cons,ih]

theorem join_get {zs : Vars} (hk : keys xs = keys ys) (hz : joinVars xs ys = some zs)
    (hg : get ys x = get xs x) : get zs x = get xs x := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => cases hz; rfl
    | cons => contradiction
  | cons p xs ih =>
    cases ys with
    | nil => contradiction
    | cons q ys =>
      obtain ⟨a,v⟩ := p
      obtain ⟨b,w⟩ := q
      obtain ⟨rfl,he⟩ := List.cons.inj (show a :: keys xs = b :: keys ys from hk)
      obtain ⟨ts,ht,_⟩ := join_keys he
      simp [joinVars,ht] at hz
      subst zs
      by_cases ha : a = x
      · simp only [get_cons,ha,ite_true,Option.some.injEq] at hg ⊢
        rw [hg,ite_eq_left rfl]
      · simp only [get_cons,ha,ite_false] at hg ⊢
        exact ih he ht hg

theorem mergeHeld {f : Unit → Result Vars} (v : Value) (h₀ : Finishes (f ()) (Held xs)) :
    Finishes (onTrue v xs h f) (Held xs) := by
  unfold onTrue
  cases Permissions.test v with
  | some t =>
    cases t
    · exact .inr ⟨_,_,rfl,.refl⟩
    · exact h₀
  | none =>
    rcases h₀ with he | ⟨ys,k,he,hk⟩
    · rw [he]; exact .inr ⟨xs,h,rfl,.refl⟩
    · obtain ⟨zs,hz,hzk⟩ := join_keys hk.1.symm
      rw [he]
      refine .inr ⟨zs,meet h k,?_,hzk,join_get hk.1.symm hz hk.2⟩
      simp [join,done,merge,hz,joinReturns]

theorem branch (he : Free key boundary fs xs h e d)
    (hb : Exec key boundary fs xs h (.block b) (Held xs) d) :
    Exec key boundary fs xs h (.cond e b) (Held xs) (d+1) := by
  obtain ⟨v,hv⟩ := he
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [stage_succ]
    simp only [stage,evalStmt]
    apply (hv n (by omega)).bind
    rintro _ _ ⟨rfl,rfl⟩
    exact mergeHeld v (hb n (by omega))

#assert_axioms Held.refl [propext, Classical.choice, Quot.sound] native []
#assert_axioms Held.trans [propext, Classical.choice, Quot.sound] native []
#assert_axioms Held.restore [propext, Classical.choice, Quot.sound] native []
#assert_axioms Held.set [propext, Classical.choice, Quot.sound] native []
#assert_axioms join_get [propext, Classical.choice, Quot.sound] native []
#assert_axioms mergeHeld [propext, Classical.choice, Quot.sound] native []
#assert_axioms branch [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
