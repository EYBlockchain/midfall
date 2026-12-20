import Midfall.Compiler.Coverage.SyntaxEarlyPaths

/-! Composable statement analysis including function-local early returns. -/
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


def Act (cell : Cell) (key : Option (List UInt8)) (fs : Funs)
    (xs : Vars) (h : Heap) (s : S) (post : Vars → Heap → Prop) (cost : Nat) :=
  ∀ n, cost ≤ n → Paths cell ((engine key boundary n).stmt fs xs h s) post

def Steps (cell : Cell) (key : Option (List UInt8)) (fs : Funs)
    (xs : Vars) (h : Heap) (b : Body) (post : Vars → Heap → Prop) (cost : Nat) :=
  ∀ n, cost ≤ n → Paths cell ((engine key boundary n).stmts fs xs h b) post

def Loop (cell : Cell) (key : Option (List UInt8)) (fs : Funs)
    (xs : Vars) (h : Heap) (e : E) (p b : Body) (post : Vars → Heap → Prop) (cost : Nat) :=
  ∀ n, cost ≤ n → Paths cell ((engine key boundary n).loop fs xs h e p b) post

theorem Act.of_exec (he : Exec key boundary fs xs h s post d) :
    Act cell key fs xs h s post d := fun _ h' => .finishes (he _ h')

theorem Steps.of_runs (he : Runs key boundary fs xs h b post d) :
    Steps cell key fs xs h b post d := fun _ h' => .finishes (he _ h')

theorem Act.weaken (hs : Act cell key fs xs h s post d)
    (hw : ∀ ys k, post ys k → after ys k) (hd : d ≤ n) :
    Act cell key fs xs h s after n := fun _ h' => (hs _ (hd.trans h')).weaken hw

theorem Act.block (hr : Steps cell key (YulSemantics.hoist evm b::fs) xs h b post d)
    (hp : ∀ ys k, post ys k → after (restore xs ys) k) :
    Act cell key fs xs h (.block b) after (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [stage_succ]
    simp only [stage,evalStmt,trim]
    exact (hr n (by omega)).bind fun ys k hy => .success (hp ys k hy)

theorem Act.cons (hs : Act cell key fs xs h s post d)
    (hb : ∀ ys k, post ys k → Steps cell key fs ys k b after d) :
    Steps cell key fs xs h (s::b) after (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [stmts_cons]
    exact (hs n (by omega)).bind fun ys k hy => hb ys k hy n (by omega)

theorem Act.thenExact (hs : Act cell key fs xs h s (Exact ys k) d)
    (hb : Steps cell key fs ys k b post d) :
    Steps cell key fs xs h (s::b) post (d+1) :=
  hs.cons (fun _ _ ⟨hy,hk⟩ => by rw [hy,hk]; exact hb)

theorem thenExec (hs : Exec key boundary fs xs h s (Exact ys k) d)
    (hb : Steps cell key fs ys k b post d) :
    Steps cell key fs xs h (s::b) post (d+1) :=
  (Act.of_exec hs).thenExact hb

#assert_axioms Act.of_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Steps.of_runs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Act.weaken [propext, Classical.choice, Quot.sound] native []
#assert_axioms Act.block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Act.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Act.thenExact [propext, Classical.choice, Quot.sound] native []
#assert_axioms thenExec [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Early
