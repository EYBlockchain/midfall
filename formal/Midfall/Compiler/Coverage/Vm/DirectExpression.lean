import Midfall.Compiler.Coverage.Vm.DirectViews

/-! Structural permission proof for all generated expressions, including regrouped dots, powers and compact convolutions. -/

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

theorem neg (hx : Free key boundary fs xs h a n)
    (hv : Permissions.get xs "qo_r" = some v) (hn : 1 ≤ n) :
    Free key boundary fs xs h (Optimized.Emit.neg a) (n+8) :=
  (addmod (n := n+4) (Atom.num _ (by omega)).free
    (Free.two (n := n) rfl (Atom.var hv hn).free hx hn (by omega)) hv (by omega) le_rfl).free

theorem expression (hb : Book db compact st fs parent) (hg : Placement db)
    (he : Locals db compact xs) (ha : Tuned.E db compact st d e) :
    Free key boundary fs xs h e (8*d+400) := by
  obtain ⟨v,hv⟩ := he.modulus
  induction ha with
  | lit => exact (Atom.num _ (by decide)).free
  | read hp ht => exact ((hg.room hp ht).load (by decide)).free
  | plus _ _ hx hy =>
    exact (addmod hx hy hv (by omega) (by omega)).free
  | mul _ _ hx hy =>
    exact (mulmod hx hy hv (by omega) (by omega)).free
  | neg _ hx => exact (neg hx hv (by omega)).cost (by omega)
  | sub _ hx => exact Free.two rfl (Atom.var hv (by omega)).free hx (by omega) (by omega)
  | power hp _ hx =>
    obtain ⟨u,hu⟩ := hx
    exact ((hb.fifth hg hp).invoke (.cons hu .nil) (by omega)
      (by simp) (by simp; omega)).free
  | dot hd _ _ hp hn hw hs =>
    exact sum_expr hb hg he hd hp hn (fun i hi =>
      ⟨hg.room (hw i hi).1 (hs i hi).1,hg.room (hw i hi).2 (hs i hi).2⟩)
  | conv hc _ _ _ hp hn hw hs =>
    subst compact
    apply matrix_expr hb hg he hp hn
    intro i j hi hj
    obtain ⟨h₁,h₂,h₃⟩ := hw i j hi hj
    obtain ⟨s₁,s₂,s₃⟩ := hs i j hi hj
    exact ⟨hg.room h₁ s₁,hg.room h₂ s₂,hg.room h₃ s₃⟩
  | mono _ _ hx => exact hx.cost (by omega)

#assert_axioms neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms expression [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
