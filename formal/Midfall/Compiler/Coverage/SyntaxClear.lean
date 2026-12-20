import Midfall.Compiler.Coverage.SyntaxWordLoop

/-! A shared zeroing loop for the constructor's MSM scratch and the optimized Direct helper. -/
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

open Optimized.Emit (eachWord put add)

theorem index_restore : restore xs (index x i xs) = xs := restore_append xs [(x,.number (word (32*i)))]

theorem clear_range {dst : String} (hne : dst ≠ x)
    (hx : get xs dst = some (.number (word p))) (hp : boundary ≤ p)
    (hu : p + 32*n ≤ 2^256) (hn : 32*n < 2^256)
    (ht : ∀ i, i ≤ n → ∀ k, Atom key boundary ([]::fs) (index x i xs) k e
      (.number (word (32*n))) 4) :
    Exec key boundary fs xs h
      (eachWord x e [put (add (.var dst) (.var x)) (num 0)]) (Keep xs) (24+n+2) := by
  apply each_word (P := fun _ ys _ => ys = xs) hn rfl (by decide)
  · rintro i hi ys k hy
    subst ys
    exact ht i hi k
  · rintro i hi ys k hy
    subst ys
    have hg : get (index x i xs) dst = some (.number (word p)) := by
      rw [index,get_cons,ite_eq_right (Ne.symm hne),hx]
    have ha : Atom key boundary ([]::[]::fs) (index x i xs) k (add (.var dst) (.var x))
        (.number (word (p+32*i))) 8 :=
      Atom.plus (n := 2) (.var hg (by decide)) (index_var (by decide)) (by decide) (by decide)
    have hr := word_address (p := p+32*i) (by omega) (by omega)
    have hw := Free.store ha (Atom.num 0 (by decide)).free (by decide) hr (d := 20) (by decide)
    have he := Exec.scopedBlock (b := [put (add (.var dst) (.var x)) (num 0)]) (fs := []::fs)
      (hw.one (by decide))
    apply he.weaken _ (by decide)
    rintro ys _ hy
    refine ⟨xs,?_,rfl⟩
    simpa only [Keep,restore,Nat.sub_self,List.drop_zero] using hy
  · rintro zs _ hz
    subst zs
    exact index_restore

#assert_axioms index_restore [propext, Classical.choice, Quot.sound] native []
#assert_axioms clear_range [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
