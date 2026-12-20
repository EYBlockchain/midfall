import Midfall.Compiler.Coverage.SyntaxEarlyAction

/-! Early-returning guards preserve the normal state and all protected cells. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Early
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

variable {cell : Cell} {after : Vars → Heap → Prop} {adv : Body}


theorem Act.leaveIf (hh : Saved cell h) (he : Free key boundary fs xs h e d)
    (hb : ∀ n, d ≤ n → (engine key boundary n).stmt fs xs h (.block b) = exitFun h) :
    Act cell key fs xs h (.cond e b) (Exact xs h) (d+1) := by
  obtain ⟨v,hv⟩ := he
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have hd := Nat.le_of_succ_le_succ hn
    rw [stage_succ]
    simp only [stage,evalStmt]
    apply (Paths.finishes (cell := cell) (hv n hd)).bind
    rintro _ _ ⟨rfl,rfl⟩
    dsimp only [onTrue]
    rw [hb n hd]
    cases Permissions.test v with
    | none =>
      refine ⟨_,rfl,?_,?_⟩
      · intro _ he; cases he; exact hh
      · intro _ _ he; cases he; exact ⟨rfl,rfl⟩
    | some v =>
      cases v
      · exact .success ⟨rfl,rfl⟩
      · refine ⟨_,rfl,?_,fun _ _ h => by contradiction⟩
        intro _ he; cases he; exact hh

theorem Act.leave (hh : Saved cell h) (he : Free key boundary fs xs h e d) (hd : 6 ≤ d) :
    Act cell key fs xs h (.cond e [.leave]) (Exact xs h) (d+1) := by
  apply Act.leaveIf hh he
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (hd.trans hn)
  rw [Nat.add_comm]
  rfl

theorem Act.reject (hh : Saved cell h) (he : Free key boundary fs xs h e d) (hd : 6 ≤ d) :
    Act cell key fs xs h (.cond e Weights.Batch.reject) (Exact xs h) (d+1) := by
  apply Act.leaveIf hh he
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (hd.trans hn)
  rw [Nat.add_comm]
  rfl

theorem skip (he : Atom key boundary fs xs h e (.number 0) d) :
    Exec key boundary fs xs h (.cond e b) (Exact xs h) (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [stage_succ]
    simp only [stage,evalStmt]
    apply (he n (by omega)).bind
    rintro _ _ ⟨rfl,rfl⟩
    exact .inr ⟨_,_,rfl,rfl,rfl⟩

#assert_axioms Act.leaveIf [propext, Classical.choice, Quot.sound] native []
#assert_axioms Act.leave [propext, Classical.choice, Quot.sound] native []
#assert_axioms Act.reject [propext, Classical.choice, Quot.sound] native []
#assert_axioms skip [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Early
