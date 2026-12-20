import Midfall.Compiler.Coverage.Vm.DirectInvoke

/-! The fifth-power helper only reads the modulus slot. Concrete indexed loads stay within a checked contiguous view. -/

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

theorem Book.fifth (hb : Book db compact st fs parent) (hg : Placement db)
    (hp : 0 < st.powers) :
    PureCall key fs h "qo_pow5" [v] .unknown 32 := by
  apply Located.pure (ys := [("qo_x2",.unknown),("qo_r",rvalue db key h),
    ("qo_x",v),("qo_out",.unknown)]) (hb.power hp) _ rfl
  apply Exec.thenExact (r_init hg (by decide))
  refine Exec.thenExact (Exec.introOne (v := .unknown) ?_) ?_
  · exact mulmod (n := 2) (v := rvalue db key h)
      (Atom.var (x := "qo_x") (v := v) rfl (by decide)).free (Atom.var (x := "qo_x") (v := v) rfl (by decide)).free
      rfl (by decide) (by decide)
  refine Exec.thenExact (Exec.setOne (v := .unknown) ?_) ?_
  · exact mulmod (n := 10) (v := rvalue db key h) (Atom.var (x := "qo_x") (v := v) rfl (by decide)).free
      (mulmod (n := 2) (v := rvalue db key h)
        (Atom.var (x := "qo_x2") (v := .unknown) rfl (by decide)).free
        (Atom.var (x := "qo_x2") (v := .unknown) rfl (by decide)).free rfl (by decide) (by decide)).free
      rfl (by decide) (by decide)
  exact (Runs.nil ⟨rfl,rfl⟩).cost (by decide)

theorem index_read (hp : Room (p+32*i))
    (ha : Permissions.get xs x = some (.number (word p)))
    {y : String} (hi : Permissions.get xs y = some (.number (word (32*i))))
    (hd : 6 ≤ d) :
    Atom key boundary fs xs h (load (add (.var x) (.var y)))
      (Permissions.read key h (p+32*i)) d :=
  Atom.wordLoad (n := 4) (Atom.plus (n := 1) (.var ha le_rfl) (.var hi le_rfl)
    le_rfl le_rfl) hp.1 hp.2 (by decide) hd

#assert_axioms Book.fifth [propext, Classical.choice, Quot.sound] native []
#assert_axioms index_read [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
