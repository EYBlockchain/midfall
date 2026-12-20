import Midfall.Compiler.Coverage.Vm.DirectMatrixOuter

/-! Absolute and compact relative pointers denote the same checked words for both vector helpers. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage.Permission.DirectPass

open Midfall Midfall.Yul Midfall.Assumptions Midfall.Lowering
open Source (Body)
open Scope (S E)
open YulSemantics.EVM
open YulSemantics (lookupFun hoist)
open Permissions
open Syntax.Access
open Direct (word num Tree Write Build Layout)
open Direct.Structured (Bindings Output asTree)
open Vm.Execution (vkBase)
variable {key : Option (List UInt8)} {fs parent : Funs} {whole b : Body}
  {l : Vm.Plan} {B : Bindings} {O : Output} {db : Build}
  {i j d p q n m : Nat} {xs ys zs : Vars} {vs : Values} {h k : Heap}
  {v u : Value} {s : S} {e a c : E} {t : Tree} {w : Write} {ws : List Write}
  {x : String} {post : Vars → Heap → Prop} {term : Vm.Term}
open Optimized.Emit (Stats Generated letOne assign plus mul load put add modulusAt eachWord)
variable {compact : Bool} {st : Stats} {g : Generated} {es : List E} {family : Body}
  {decl : Decider.Routine.Template} {fn : String} {ps rs : List String}
  {row : Direct.Identity FrR} {rows : Direct.Gates} {label : Option Nat}
  {a₁ a₂ a₃ a₄ : E} {v₁ v₂ v₃ : Value} {off : Nat}
  {args : List E} {ws' : Values} {t₀ : Nat}
  {r z : Nat}

structure Locals (db : Build) (compact : Bool) (xs : Vars) : Prop where
  modulus : ∃ v, Permissions.get xs "qo_r" = some v
  base : compact = true → Permissions.get xs "qc_temp" =
    some (.number (word (db.layout.power db.layout.count)))

theorem Locals.addr (he : Locals db compact xs) (hg : Placement db) (p : Nat) (hd : 4 ≤ d) :
    Atom key boundary fs xs h (Tuned.pointer db compact p) (.number (word p)) d := by
  cases compact with
  | false => exact .num p (by omega)
  | true =>
    have hv := Atom.var (key := key) (lim := boundary) (fs := fs) (h := h)
      (n := 1) (he.base rfl) le_rfl
    rw [Tuned.pointer,ite_eq_left rfl,CompactDirect.address]
    split
    · rename_i hbase
      rw [hbase]
      exact hv.cost (by omega)
    · split
      · rename_i hl
        have hx := Atom.minus hv (.num (db.layout.power db.layout.count - p) le_rfl)
          le_rfl (Nat.sub_le _ _) hg.endPower hd
        rw [Nat.sub_sub_self hl.le] at hx
        exact hx
      · rename_i hu
        have hx := Atom.plus hv (.num (p-db.layout.power db.layout.count) le_rfl) le_rfl hd
        rw [Nat.add_sub_of_le (Nat.le_of_not_lt hu)] at hx
        exact hx

theorem sum_expr (hb : Book db compact st fs parent) (hg : Placement db)
    (he : Locals db compact xs) (hd : 0 < st.dots) (hp : 0 < n) (hn : n ≤ 256)
    (hr : ∀ i, i < n → Room (p+32*i) ∧ Room (q+32*i)) :
    Free key boundary fs xs h (Tuned.sumCall db compact p q n) 400 := by
  apply Atom.free (v := .unknown)
  exact (hb.sum hg hd hp hn hr).invoke (n := 320)
    (.cons (he.addr hg p (by decide)) (.cons (he.addr hg q (by decide))
      (.cons (.num _ (by decide)) .nil))) (by decide) (by simp) (by simp)

theorem matrix_expr (hb : Book db true st fs parent) (hg : Placement db)
    (he : Locals db true xs) (hp : 0 < n) (hn : n ≤ 32)
    (hr : ∀ i j, i < n → j < n → Room (p+32*(i+j)) ∧ Room (q+32*i) ∧ Room (r+32*j)) :
    Free key boundary fs xs h (Tuned.matrix db p q r n) 400 := by
  apply Atom.free (v := .unknown)
  exact (hb.convolution hg hp hn hr).invoke (n := 320)
    (.cons (he.addr hg p (by decide)) (.cons (he.addr hg q (by decide))
      (.cons (he.addr hg r (by decide)) (.cons (.num _ (by decide)) .nil))))
    (by decide) (by simp) (by simp)

#assert_axioms Locals.addr [propext, Classical.choice, Quot.sound] native []
#assert_axioms sum_expr [propext, Classical.choice, Quot.sound] native []
#assert_axioms matrix_expr [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
