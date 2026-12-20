import Midfall.Compiler.Coverage.SyntaxSaved
import Midfall.Compiler.Coverage.SyntaxStop

/-! Pure guard branches preserve the heap exactly on any continuing path. -/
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


theorem Exec.thenExact {rest : Body}
    (hs : Exec key lim fs xs h s (Exact ys k) d)
    (hb : Runs key lim fs ys k rest post d) :
    Runs key lim fs xs h (s::rest) post (d+1) :=
  hs.cons (fun _ _ ⟨hy,hk⟩ => by rw [hy,hk]; exact hb)

theorem Exec.rejectPure (he : Free key lim fs xs h e n)
    (hb : Exec key lim fs xs h (.block b) Stops n) :
    Exec key lim fs xs h (.cond e b) (Exact xs h) (n+1) := by
  obtain ⟨v,hv⟩ := he
  intro m hm
  cases m with
  | zero => omega
  | succ m =>
    have hd := Nat.le_of_succ_le_succ hm
    rw [stage_succ]
    simp only [stage,evalStmt]
    apply (hv m hd).bind
    rintro _ _ ⟨rfl,rfl⟩
    dsimp only [onTrue]
    rw [(hb m hd).stops]
    cases Permissions.test v with
    | none => exact .inr ⟨xs,_,rfl,rfl,rfl⟩
    | some v => cases v <;> first | exact .inl rfl | exact .inr ⟨xs,_,rfl,rfl,rfl⟩

theorem External.failBlock (env : External key fs)
    (he : Free key boundary ([]::fs) xs h e 128) (hd : 133 ≤ d) :
    Exec key boundary fs xs h (.block [.exprStmt (.call "fail" [e])]) Stops d := by
  obtain ⟨v,hv⟩ := he
  have hh : Eval key boundary ([]::fs) xs h (.call "fail" [e]) (fun _ _ => False) 130 :=
    env.push.failure hv (by decide) (by decide)
  apply Exec.cost (d := 133) _ hd
  exact Exec.block ((Exec.effect (post := Stops) hh fun _ _ h' => h').one (by decide))
    (fun _ _ h' => h')

theorem External.failIf (env : External key fs)
    (he : Free key boundary fs xs h e n) (ha : Free key boundary ([]::fs) xs h a 128)
    (hd : 133 ≤ n) :
    Exec key boundary fs xs h (.cond e [.exprStmt (.call "fail" [a])]) (Exact xs h) (n+1) :=
  Exec.rejectPure he (env.failBlock ha hd)

theorem Exec.thenSet {rest : Body}
    (he : Free key lim fs xs h e n)
    (hb : ∀ v, Runs key lim fs (Permissions.set xs x v) h rest post (n+1)) :
    Runs key lim fs xs h (.assign [x] e :: rest) post (n+2) := by
  obtain ⟨v,hv⟩ := he
  exact (Exec.setOne hv).thenExact (hb v)

#assert_axioms Exec.thenExact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.rejectPure [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.failBlock [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.failIf [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.thenSet [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
