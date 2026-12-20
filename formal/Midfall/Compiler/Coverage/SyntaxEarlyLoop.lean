import Midfall.Compiler.Coverage.SyntaxEarlyAction

/-! Loop rules that include abstract function returns from arbitrary iterations. -/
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


theorem Loop.done (he : Atom key boundary fs xs h e (.number 0) d) (hp : post xs h) :
    Loop cell key fs xs h e adv b post (d+1) :=
  fun _ hn => .finishes (Iter.done he hp _ hn)

theorem Loop.step (he : Atom key boundary fs xs h e (.number 1) d) (hd : 3 ≤ d)
    (hb : Act cell key fs xs h (.block b) after d)
    (hr : ∀ ys k, after ys k → Loop cell key fs ys k e [] b post d) :
    Loop cell key fs xs h e [] b post (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have hw := Nat.le_of_succ_le_succ hn
    rw [stage_succ]
    simp only [stage,evalLoop]
    apply (Paths.finishes (cell := cell) (he n hw)).bind
    rintro _ _ ⟨rfl,rfl⟩
    simp only [show (1 : U256) ≠ 0 by decide,ite_false]
    apply (hb n hw).bind
    intro ys k ha
    have hh : Exec key boundary fs ys k (.block []) (Exact ys k) 2 := by
      apply Exec.block (Runs.nil (post := Exact ys k) ⟨rfl,rfl⟩)
      rintro _ _ ⟨rfl,rfl⟩
      rw [restore,Nat.sub_self,List.drop_zero]
      exact ⟨rfl,rfl⟩
    apply (Paths.finishes (cell := cell) (hh n (by omega))).bind
    rintro _ _ ⟨rfl,rfl⟩
    exact hr _ _ ha n hw

theorem Act.loop (hd : 1 ≤ d) (hr : Loop cell key ([]::fs) xs h e [] b post d)
    (hw : ∀ ys k, post ys k → after (restore xs ys) k) :
    Act cell key fs xs h (.forLoop [] e [] b) after (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have hw' := Nat.le_of_succ_le_succ hn
    rw [stage_succ]
    simp only [stage,evalStmt,trim]
    refine Paths.bind (p := post) ?_ (fun ys k hy => .success (hw ys k hy))
    have hi : Runs key boundary ([]::fs) xs h [] (Exact xs h) 1 := Runs.nil ⟨rfl,rfl⟩
    apply (Paths.finishes (cell := cell) (hi n (hd.trans hw'))).bind
    rintro _ _ ⟨rfl,rfl⟩
    exact hr n hw'

#assert_axioms Loop.done [propext, Classical.choice, Quot.sound] native []
#assert_axioms Loop.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Act.loop [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Early
