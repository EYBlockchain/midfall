import Midfall.Compiler.Coverage.SyntaxAct

/-! Loop induction for the existing abstract interpreter. Only one extra depth unit is spent per iteration. -/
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

variable {post after localPost : Vars → Heap → Prop} {i p : Body}

def Iter (key : Option (List UInt8)) (lim : Nat) (fs : Funs)
    (xs : Vars) (h : Heap) (e : E) (p b : Body) (post : Vars → Heap → Prop) (cost : Nat) :=
  ∀ n, cost ≤ n → Finishes ((engine key lim n).loop fs xs h e p b) post

theorem Iter.cost (hi : Iter key lim fs xs h e p b post d) (hd : d ≤ n) :
    Iter key lim fs xs h e p b post n :=
  fun _ hw => hi _ (hd.trans hw)

theorem Iter.done (he : Atom key lim fs xs h e (.number 0) d) (hp : post xs h) :
    Iter key lim fs xs h e p b post (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [stage_succ]
    simp only [stage,evalLoop]
    apply (he n (by omega)).bind
    rintro _ _ ⟨rfl,rfl⟩
    simp only [ite_true]
    exact .inr ⟨_,_,rfl,hp⟩

theorem Iter.step {c : U256} (he : Atom key lim fs xs h e (.number c) d)
    (hc : c ≠ 0) (hb : Exec key lim fs xs h (.block b) after d)
    (hp : ∀ ys k, after ys k → Exec key lim fs ys k (.block p) localPost d)
    (hr : ∀ ys k, localPost ys k → Iter key lim fs ys k e p b post d) :
    Iter key lim fs xs h e p b post (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have hd : d ≤ n := by omega
    rw [stage_succ]
    simp only [stage,evalLoop]
    apply (he n hd).bind
    rintro _ _ ⟨rfl,rfl⟩
    simp only [hc,ite_false]
    apply (hb n hd).bind
    intro ys k ha
    apply (hp ys k ha n hd).bind
    exact fun vs m hm => hr vs m hm n hd

theorem Iter.walk {j : Nat}
    (inv mid : Nat → Vars → Heap → Prop)
    (he : ∀ ix, ix < j → ∀ xs h, inv ix xs h →
      ∃ c, Atom key lim fs xs h e (.number c) d ∧ c ≠ 0)
    (hb : ∀ ix, ix < j → ∀ xs h, inv ix xs h → Exec key lim fs xs h (.block b) (mid ix) d)
    (hp : ∀ ix, ix < j → ∀ xs h, mid ix xs h → Exec key lim fs xs h (.block p) (inv (ix+1)) d)
    (hf : ∀ xs h, inv j xs h → Atom key lim fs xs h e (.number 0) d ∧ post xs h)
    (hi : inv 0 xs h) : Iter key lim fs xs h e p b post (d+j+1) := by
  suffices aux : ∀ left ix, ix + left = j →
      ∀ xs h, inv ix xs h → Iter key lim fs xs h e p b post (d+left+1) from aux j 0 (by omega) xs h hi
  intro left
  induction left with
  | zero =>
    intro ix hx xs h hy
    rw [show ix = j by omega] at hy
    exact Iter.done (hf xs h hy).1 (hf xs h hy).2
  | succ left ih =>
    intro ix hx xs h hy
    have lt : ix < j := by omega
    obtain ⟨c,hc,hc'⟩ := he ix lt xs h hy
    exact Iter.step (hc.cost (by omega)) hc' ((hb ix lt xs h hy).cost (by omega))
      (fun ys k hk => (hp ix lt ys k hk).cost (by omega)) (ih (ix+1) (by omega))

theorem Exec.loop
    (hi : Runs key lim (YulSemantics.hoist evm i :: fs) xs h i after d)
    (hr : ∀ ys k, after ys k →
      Iter key lim (YulSemantics.hoist evm i :: fs) ys k e p b localPost d)
    (hw : ∀ ys k, localPost ys k → post (restore xs ys) k) :
    Exec key lim fs xs h (.forLoop i e p b) post (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have hd : d ≤ n := by omega
    rw [stage_succ]
    simp only [stage,evalStmt,trim]
    refine Finishes.bind (post := localPost) ?_ (fun ys k hy => .inr ⟨_,_,rfl,hw ys k hy⟩)
    exact (hi n hd).bind fun ys k hy => hr ys k hy n hd

#assert_axioms Iter.done [propext, Classical.choice, Quot.sound] native []
#assert_axioms Iter.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Iter.walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.loop [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
