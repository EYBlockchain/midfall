import Midfall.Compiler.Coverage.SyntaxAccess

/-! Splitting and composing the memory checker at arbitrary statement boundaries. -/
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

variable {post post' : Vars → Heap → Prop}

theorem Finishes.inv {out : Result α} {p : β → Heap → Prop} {f : α → Heap → Result β}
    (h : Finishes (Permissions.next out f) p) :
    out = stopped ∨ ∃ v k, out = done v k ∧ Finishes (f v k) p := by
  cases out with
  | none => cases h.ok
  | some r =>
    rcases r with ⟨more,returned⟩
    cases more with
    | none =>
      cases returned with
      | none => exact .inl rfl
      | some z =>
        rcases h with h|⟨v,k,h,_⟩ <;> simp [Permissions.next,done,stopped] at h
    | some pair =>
      rcases pair with ⟨v,k⟩
      cases returned with
      | none =>
        refine .inr ⟨v,k,rfl,?_⟩
        rw [show (some ⟨some (v,k),none⟩ : Result α) = done v k from rfl,next_done] at h
        exact h
      | some z =>
        cases hf : f v k with
        | none =>
          simp only [Finishes,Permissions.next,hf,done,stopped,Option.bind_eq_bind,
            Option.bind_some,Option.bind_none] at h
          simp at h
        | some y =>
          rcases y with ⟨m,fz⟩
          cases fz <;> rcases h with h|⟨v',k',h,_⟩ <;>
            simp [Permissions.next,hf,stopped,done,joinReturns] at h

theorem stage_succ (key : Option (List UInt8)) (lim n : Nat) :
    engine key lim (n+1) = stage key lim (engine key lim n) := rfl

theorem stmts_cons (key : Option (List UInt8)) (lim n : Nat) (fs : Funs)
    (xs : Vars) (h : Heap) (s : S) (b : Body) :
    (engine key lim (n+1)).stmts fs xs h (s::b) =
    next ((engine key lim n).stmt fs xs h s) (fun ys k => (engine key lim n).stmts fs ys k b) :=
  rfl

theorem append {a : Body} {n : Nat}
    (h₁ : Finishes ((engine key lim n).stmts fs xs h a) post)
    (h₂ : ∀ ys k, post ys k → Finishes ((engine key lim (n-a.length)).stmts fs ys k b) post') :
    Finishes ((engine key lim n).stmts fs xs h (a ++ b)) post' := by
  induction a generalizing xs h n with
  | nil =>
    cases n with
    | zero => cases h₁.ok
    | succ n =>
      rcases h₁ with r|⟨ys,k,r,hy⟩
      · cases r
      · change (done xs h : Result Vars) = done ys k at r
        simp only [done,Option.some.injEq,Permissions.Flow.mk.injEq,Prod.mk.injEq] at r
        obtain ⟨⟨rfl,rfl⟩,_⟩ := r
        exact h₂ xs h hy
  | cons s a ih =>
    cases n with
    | zero => cases h₁.ok
    | succ n =>
      rw [stmts_cons] at h₁
      rw [List.cons_append,stmts_cons]
      rcases h₁.inv with he | ⟨ys,k,he,hy⟩
      · rw [he,next_stop]
        exact .inl rfl
      · rw [he,next_done]
        rw [List.length_cons,Nat.succ_sub_succ_eq_sub] at h₂
        exact ih hy h₂

theorem Runs.append {a : Body} (ha : Runs key lim fs xs h a post d)
    (hb : ∀ ys k, post ys k → Runs key lim fs ys k b post' m)
    (ha' : d ≤ n) (hb' : a.length + m ≤ n) :
    Runs key lim fs xs h (a ++ b) post' n := by
  intro w hw
  apply Access.append (ha w (ha'.trans hw))
  exact fun ys k hk => hb ys k hk _ (by omega)

theorem Runs.nil (hp : post xs h) : Runs key lim fs xs h [] post 1 := by
  intro n hn
  cases n with
  | zero => omega
  | succ n => exact .inr ⟨xs,h,rfl,hp⟩

theorem Runs.cons
    (hs : ∀ n, d ≤ n → Finishes ((engine key lim n).stmt fs xs h s) post)
    (hb : ∀ ys k, post ys k → Runs key lim fs ys k b post' d) :
    Runs key lim fs xs h (s::b) post' (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have hw : d ≤ n := Nat.le_of_succ_le_succ hn
    rw [stmts_cons]
    exact (hs n hw).bind fun ys k hk => hb ys k hk n hw

theorem Runs.weaken (ha : Runs key lim fs xs h b post m)
    (hw : ∀ ys k, post ys k → post' ys k) (hc : m ≤ n) : Runs key lim fs xs h b post' n :=
  fun _ hk => (ha _ (hc.trans hk)).weaken hw

theorem Runs.cost (ha : Runs key lim fs xs h b post m) (hc : m ≤ n) :
    Runs key lim fs xs h b post n := ha.weaken (fun _ _ h => h) hc

#assert_axioms Finishes.inv [propext, Quot.sound] native []
#assert_axioms append [propext, Quot.sound] native []
#assert_axioms Runs.append [propext, Quot.sound] native []
#assert_axioms Runs.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Runs.cost [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
