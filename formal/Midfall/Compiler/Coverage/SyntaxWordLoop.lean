import Midfall.Compiler.Coverage.SyntaxFree
import Midfall.Compiler.Optimized.Helpers

/-! Bound the recursion depth of a word-indexed loop with any per-iteration invariant. -/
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

open Optimized.Emit (eachWord)
open YulSemantics (Stmt)

def Exact (xs : Vars) (h : Heap) (ys : Vars) (k : Heap) : Prop := ys = xs ∧ k = h

theorem Exec.introOne (he : Atom key lim fs xs h a v n) :
    Exec key lim fs xs h (.letDecl [x] (some a)) (Exact ((x,v)::xs) h) (n+1) :=
  Exec.init he fun _ _ ⟨hh,hk⟩ => by rw [hh]; exact ⟨rfl,hk⟩

theorem Exec.setOne (he : Atom key lim fs xs h a v n) :
    Exec key lim fs xs h (.assign [x] a) (Exact (Permissions.set xs x v) h) (n+1) :=
  Exec.assign he fun _ _ ⟨hh,hk⟩ => by rw [hh]; exact ⟨rfl,hk⟩

theorem Exec.exactBlock (hr : Runs key lim (YulSemantics.hoist evm b :: fs) xs h b (Exact ys k) d) :
    Exec key lim fs xs h (.block b) (Exact (restore xs ys) k) (d+1) :=
  Exec.block hr fun _ _ hy => ⟨congrArg (restore xs) hy.1,hy.2⟩

def index (x : String) (i : Nat) (xs : Vars) : Vars :=
  (x,.number (word (32*i))) :: xs

theorem index_var (hn : 1 ≤ n) :
    Atom key lim fs (index x i xs) h (.var x) (.number (word (32*i))) n :=
  Atom.var (by rw [index,get_cons,ite_eq_left rfl]) hn

theorem index_update :
    Exec key lim fs (index x i xs) h
      (.block [.assign [x] (.builtin .add [.var x,num 32])]) (Exact (index x (i+1) xs) h) 12 := by
  have he : Atom key lim ([]::fs) (index x i xs) h (.builtin .add [.var x,num 32])
      (.number (word (32*(i+1)))) 9 := by
    rw [Nat.mul_add,Nat.mul_one]
    exact Atom.plus (n := 2) (index_var (by decide)) (.num _ (by decide)) (by decide) (by decide)
  have ht := Exec.exactBlock (b := [.assign [x] (.builtin .add [.var x,num 32])])
    (fs := fs) ((Exec.setOne (x := x) he).one (by decide))
  simpa only [index,Permissions.set,ite_true,restore,List.length_cons,Nat.sub_self,List.drop_zero] using ht

def WithIndex (x : String) (prop : Nat → Vars → Heap → Prop) (i : Nat)
    (ys : Vars) (h : Heap) := ∃ xs, ys = index x i xs ∧ prop i xs h

theorem each_word {P : Nat → Vars → Heap → Prop} (hn : 32*n < 2^256)
    (hi : P 0 xs h) (hd : 12 ≤ d)
    (ht : ∀ i, i ≤ n → ∀ ys k, P i ys k →
      Atom key lim ([]::fs) (index x i ys) k e (.number (word (32*n))) 4)
    (hb : ∀ i, i < n → ∀ ys k, P i ys k →
      Exec key lim ([]::fs) (index x i ys) k (.block b)
        (fun vs m => ∃ zs, vs = index x i zs ∧ P (i+1) zs m) d)
    (hf : ∀ ys k, P n ys k → post (restore xs (index x n ys)) k) :
    Exec key lim fs xs h (eachWord x e b) post (d+n+2) := by
  have ha : Runs key lim ([]::fs) xs h [.letDecl [x] (some (num 0))]
      (Exact (index x 0 xs) h) (d+n+1) :=
    ((Exec.introOne (x := x) (Atom.num 0 (n := 1) (by decide))).one (by decide)).cost (by omega)
  apply Exec.loop (localPost := WithIndex x P n) ha
  · intro ys k hy
    obtain ⟨rfl,rfl⟩ := hy
    apply Iter.walk (j := n) (d := d) (WithIndex x P) (fun i vs m =>
      ∃ zs, vs = index x i zs ∧ P (i+1) zs m)
    · rintro i hlt _ t ⟨us,rfl,hu⟩
      have hh := Atom.lt (index_var (by decide)) (ht i hlt.le us t hu) (by decide)
        (by omega) hn (d := d) (by omega)
      rw [ite_eq_left (show 32*i < 32*n by omega)] at hh
      exact ⟨1,hh,by decide⟩
    · rintro i hlt _ t ⟨us,rfl,hu⟩
      exact hb i hlt us t hu
    · rintro i _ _ t ⟨us,rfl,hu⟩
      exact (index_update (x := x) (i := i) (xs := us)).weaken
        (fun _ _ h' => ⟨us,h'.1,h'.2.symm ▸ hu⟩) hd
    · rintro _ t ⟨us,rfl,hu⟩
      have hh := Atom.lt (index_var (by decide)) (ht n le_rfl us t hu) (by decide)
        hn hn (d := d) (by omega)
      rw [ite_eq_right (lt_irrefl _)] at hh
      exact ⟨hh,us,rfl,hu⟩
    · exact ⟨xs,rfl,hi⟩
  · rintro _ t ⟨ys,rfl,hy⟩
    exact hf ys t hy

#assert_axioms Exec.introOne [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.setOne [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.exactBlock [propext, Classical.choice, Quot.sound] native []
#assert_axioms index_var [propext, Classical.choice, Quot.sound] native []
#assert_axioms index_update [propext, Classical.choice, Quot.sound] native []
#assert_axioms each_word [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
