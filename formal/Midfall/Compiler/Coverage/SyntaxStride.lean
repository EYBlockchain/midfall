import Midfall.Compiler.Coverage.SyntaxWordLoop

/-! Exact loop depth for increasing pointers with a fixed positive byte stride. -/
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


def cursor (x : String) (p q i : Nat) (xs : Vars) : Vars :=
  (x,.number (word (p+i*q))) :: xs

theorem cursor_var (hn : 1 ≤ n) :
    Atom key lim fs (cursor x p q i xs) h (.var x) (.number (word (p+i*q))) n :=
  Atom.var (by rw [cursor,get_cons,ite_eq_left rfl]) hn

theorem cursor_next :
    Exec key lim fs (cursor x p q i xs) h
      (.block [.assign [x] (.builtin .add [.var x,num q])]) (Keep (cursor x p q (i+1) xs)) 12 := by
  have he : Atom key lim ([]::fs) (cursor x p q i xs) h (.builtin .add [.var x,num q])
      (.number (word (p+(i+1)*q))) 9 := by
    rw [Nat.add_mul,Nat.one_mul,← Nat.add_assoc]
    exact Atom.plus (n := 2) (cursor_var (by decide)) (.num _ (by decide)) (by decide) (by decide)
  have ht := Exec.scopedBlock (b := [.assign [x] (.builtin .add [.var x,num q])])
    (fs := fs) ((Exec.update (x := x) he).one (by decide))
  simpa only [cursor,Permissions.set,ite_true,restore,List.length_cons,Nat.sub_self,List.drop_zero] using ht

theorem stride (hq : 0 < q) (hn : p+n*q < 2^256) (hd : 12 ≤ d)
    (hb : ∀ i, i < n → ∀ k, Exec key lim ([]::fs)
      (cursor x p q i xs) k (.block b) (Keep (cursor x p q i xs)) d) :
    Exec key lim fs xs h (.forLoop [.letDecl [x] (some (num p))]
      (.builtin .lt [.var x,num (p+n*q)]) [.assign [x] (.builtin .add [.var x,num q])] b)
      (Keep xs) (d+n+2) := by
  have ha : Runs key lim ([]::fs) xs h [.letDecl [x] (some (num p))]
      (Keep (cursor x p q 0 xs)) (d+n+1) := by
    rw [cursor,Nat.zero_mul,Nat.add_zero]
    exact ((Exec.fixed (x := x) (Atom.num p (n := 1) (by decide))).one (by decide)).cost (by omega)
  apply Exec.loop (localPost := Keep (cursor x p q n xs)) ha
  · intro ys k hy
    unfold Keep at hy
    rw [hy]
    apply Iter.walk (j := n) (d := d) (fun i => Keep (cursor x p q i xs))
      (fun i => Keep (cursor x p q i xs))
    · rintro i hlt _ t (rfl : _ = _)
      have hi := Nat.mul_lt_mul_of_pos_right hlt hq
      have hh := Atom.lt (cursor_var (i := i) (x := x) (xs := xs) (q := q) (p := p)
        (key := key) (lim := lim) (fs := []::fs) (h := t) (n := 2) (by decide))
        (.num (p+n*q) (by decide)) (by decide) (by omega) hn (d := d) (by omega)
      rw [ite_eq_left (show p+i*q < p+n*q by omega)] at hh
      exact ⟨1,hh,by decide⟩
    · rintro i hlt _ t (rfl : _ = _)
      exact hb i hlt t
    · rintro i _ _ t (rfl : _ = _)
      exact cursor_next.cost hd
    · rintro _ t (rfl : _ = _)
      have hh := Atom.lt (cursor_var (i := n) (x := x) (xs := xs) (q := q) (p := p)
        (key := key) (lim := lim) (fs := []::fs) (h := t) (n := 2) (by decide))
        (.num (p+n*q) (by decide)) (by decide) hn hn (d := d) (by omega)
      rw [ite_eq_right (lt_irrefl _)] at hh
      exact ⟨hh,rfl⟩
    · rfl
  · rintro _ t (rfl : _ = _)
    exact restore_append xs [(x,.number (word (p+n*q)))]

#assert_axioms cursor_var [propext, Classical.choice, Quot.sound] native []
#assert_axioms cursor_next [propext, Classical.choice, Quot.sound] native []
#assert_axioms stride [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
