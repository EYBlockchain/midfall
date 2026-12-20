import Midfall.Compiler.Coverage.Flow.AccessWindow

/-! Permission rules for copying, static precompile calls, returndata checks and non-returning guards. -/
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

theorem move (ha : Atom key boundary fs xs h a (.number (word p)) 6)
    (hc : Atom key boundary fs xs h c (.number (word q)) 6)
    (hp : Window p n) (hq : Window q n) (hn : 0 < n) (hd : 11 ≤ d) :
    Exec key boundary fs xs h (Final.copy a c n) (Keep xs) d :=
  (Exec.keep (Eval.copy ha hc (.num n (by decide)) (by decide)
    (hp.range hn) (hq.range hn) (d := 10) (by decide))).cost hd

theorem dispatch (price addr : Nat) (ha : Atom key boundary fs xs h a (.number (word p)) 6)
    (hc : Atom key boundary fs xs h c (.number (word q)) 6)
    (hp : Window p n) (hq : Window q m) (hn : 0 < n) (hm : 0 < m) (hd : 14 ≤ d) :
    Exec key boundary fs xs h
      (.assign [x] (.builtin .staticcall [num price,num addr,a,num n,c,num m]))
      (Keep (Permissions.set xs x .unknown)) d := by
  apply Exec.cost (d := 14) _ hd
  apply Exec.assign (Eval.staticcall (.num _ (by decide)) (.num _ (by decide)) ha
    (.num _ (by decide)) hc (.num _ (by decide)) (by decide)
    (hp.range hn) (hq.range hm) (by decide))
  rintro _ _ ⟨rfl,_⟩
  rfl

theorem sizeFlag (hx : x ∈ keys xs) (n : Nat) (hd : 10 ≤ d) :
    Free key boundary fs xs h
      (.builtin .and [.var x,.builtin .eq [.builtin .returndatasize [],num n]]) d := by
  have hr : Atom key boundary fs xs h (.builtin .returndatasize []) .unknown 3 :=
    Atom.builtin (n := 1) (by decide) .nil rfl (by decide)
  exact Free.two (n := 7) rfl (.var hx (by decide))
    (Free.two rfl hr.free (Atom.num n (by decide)).free (by decide) (by decide)) (by decide) hd

theorem guardFlag (hf : Fails key fs) (hx : x ∈ keys xs) (err : Nat) (hd : 23 ≤ d) :
    Exec key boundary fs xs h (Final.requireFlag x err) (Exact xs h) d := by
  have hz : Free key boundary fs xs h (.builtin .iszero [.var x]) 22 :=
    Free.one (n := 2) rfl (.var hx (by decide)) (by decide) (by decide)
  exact (hf.cond err hz le_rfl).cost hd

theorem assigned (ha : Free key boundary fs xs h e 10) (hd : 11 ≤ d) :
    Exec key boundary fs xs h (.assign [x] e) (Same xs) d :=
  (Exec.assign ha.single (fun _ _ _ => keys_setMany ..)).cost hd

#assert_axioms move [propext, Classical.choice, Quot.sound] native []
#assert_axioms dispatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms sizeFlag [propext, Classical.choice, Quot.sound] native []
#assert_axioms guardFlag [propext, Classical.choice, Quot.sound] native []
#assert_axioms assigned [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
