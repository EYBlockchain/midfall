import Midfall.Compiler.Coverage.SyntaxOps

/-! Structural memory-check rules for straight-line code, control branches and loops. -/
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

variable {post after : Vars → Heap → Prop} {p : Values → Heap → Prop} {ns : Names}

def Exec (key : Option (List UInt8)) (lim : Nat) (fs : Funs)
    (xs : Vars) (h : Heap) (s : S) (post : Vars → Heap → Prop) (cost : Nat) :=
  ∀ n, cost ≤ n → Finishes ((engine key lim n).stmt fs xs h s) post

theorem Exec.cost (hs : Exec key lim fs xs h s post d) (hd : d ≤ n) :
    Exec key lim fs xs h s post n :=
  fun _ hw => hs _ (hd.trans hw)

theorem Exec.weaken (hs : Exec key lim fs xs h s post d)
    (hc : ∀ ys k, post ys k → after ys k) (hd : d ≤ n) :
    Exec key lim fs xs h s after n :=
  fun _ hw => (hs _ (hd.trans hw)).weaken hc

theorem Exec.block (hr : Runs key lim (YulSemantics.hoist evm b :: fs) xs h b after d)
    (hp : ∀ ys k, after ys k → post (restore xs ys) k) :
    Exec key lim fs xs h (.block b) post (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [stage_succ]
    simp only [stage,evalStmt,trim]
    exact (hr n (by omega)).bind fun ys k hy => .inr ⟨_,_,rfl,hp ys k hy⟩

theorem Exec.funDef {f : String} {rs : Names} (hp : post xs h) (hn : 1 ≤ n) :
    Exec key lim fs xs h (.funDef f ns rs b) post n := by
  intro w hw
  cases w with
  | zero => omega
  | succ => exact .inr ⟨_,_,rfl,hp⟩

theorem Exec.empty (hp : post (zeros ns ++ xs) h) (hn : 1 ≤ n) :
    Exec key lim fs xs h (.letDecl ns none) post n := by
  intro w hw
  cases w with
  | zero => omega
  | succ => exact .inr ⟨_,_,rfl,hp⟩

theorem Exec.init (he : Eval key lim fs xs h e p n)
    (hp : ∀ vs k, p vs k → post (ns.zip vs ++ xs) k) :
    Exec key lim fs xs h (.letDecl ns (some e)) post (n+1) := by
  intro w hw
  cases w with
  | zero => omega
  | succ w =>
    rw [stage_succ]
    simp only [stage,evalStmt]
    exact (he w (by omega)).bind fun vs k hy => .inr ⟨_,_,rfl,hp vs k hy⟩

theorem Exec.assign (he : Eval key lim fs xs h e p n)
    (hp : ∀ vs k, p vs k → post (setMany xs ns vs) k) :
    Exec key lim fs xs h (.assign ns e) post (n+1) := by
  intro w hw
  cases w with
  | zero => omega
  | succ w =>
    rw [stage_succ]
    simp only [stage,evalStmt]
    exact (he w (by omega)).bind fun vs k hy => .inr ⟨_,_,rfl,hp vs k hy⟩

theorem Exec.effect (he : Eval key lim fs xs h e p n)
    (hp : ∀ vs k, p vs k → post xs k) :
    Exec key lim fs xs h (.exprStmt e) post (n+1) := by
  intro w hw
  cases w with
  | zero => omega
  | succ w =>
    rw [stage_succ]
    simp only [stage,evalStmt]
    exact (he w (by omega)).bind fun vs k hy => .inr ⟨_,_,rfl,hp vs k hy⟩

theorem Exec.cond (he : Eval key lim fs xs h e p n)
    (ha : ∀ vs k, p vs k → ∃ v, vs = [v])
    (hb : ∀ vs k, p vs k → Exec key lim fs xs k (.block b) (Same xs) n) :
    Exec key lim fs xs h (.cond e b) (Same xs) (n+1) := by
  intro w hw
  cases w with
  | zero => omega
  | succ w =>
    rw [stage_succ]
    simp only [stage,evalStmt]
    apply (he w (by omega)).bind
    intro vs k hy
    obtain ⟨v,rfl⟩ := ha vs k hy
    exact on_true v (hb _ k hy w (by omega))

theorem Exec.switch {arms : List (YulSemantics.Literal × Body)} {alt : Option Body}
    {c : U256} (he : Atom key lim fs xs h e (.number c) n)
    (hb : Exec key lim fs xs h (.block (YulSemantics.selectSwitch evm c arms alt)) post n) :
    Exec key lim fs xs h (.switch e arms alt) post (n+1) := by
  intro w hw
  cases w with
  | zero => omega
  | succ w =>
    rw [stage_succ]
    simp only [stage,evalStmt]
    apply (he w (by omega)).bind
    rintro _ _ ⟨rfl,rfl⟩
    exact hb w (by omega)

theorem Exec.cons (hs : Exec key lim fs xs h s post d)
    (hb : ∀ ys k, post ys k → Runs key lim fs ys k b after d) :
    Runs key lim fs xs h (s::b) after (d+1) :=
  Runs.cons hs hb

theorem Exec.one (hs : Exec key lim fs xs h s post d) (hd : 1 ≤ d) :
    Runs key lim fs xs h [s] post (d+1) :=
  hs.cons fun _ _ hk => (Runs.nil hk).cost hd

#assert_axioms Exec.block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.init [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.assign [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.effect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.cond [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.switch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.cons [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
