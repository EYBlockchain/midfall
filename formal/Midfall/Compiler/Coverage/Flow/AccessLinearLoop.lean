import Midfall.Compiler.Coverage.Flow.AccessLinearState

/-! The loop in the generated linearization uses the actual domain exponent as its bound. -/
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

open Midfall.LoweringV3.QuotientRows

variable {arg : Value}

theorem linTest (hi : i ≤ n) (hn : n < 64) :
    Atom key boundary fs (linVars xs n arg i v u) h Split.cond
      (.number (if i < n then 1 else 0)) 32 := by
  exact Atom.lt (n := 2) (.var rfl (by decide)) (.var rfl (by decide))
    (by decide) (by omega) (by omega) (by decide)

theorem linWalk (hr : "r" ∈ keys xs) (hn : n < 64) :
    Iter key boundary fs (linVars xs n arg 0 v u) h Split.cond Split.post Split.body
      (linInv xs n arg n) 100 := by
  apply Iter.cost (d := 32+n+1) _ (by omega)
  apply Iter.walk (d := 32) (j := n) (linInv xs n arg) (linInv xs n arg)
  · rintro i hi _ k ⟨a,b,rfl⟩
    refine ⟨1,?_,by decide⟩
    simpa only [ite_eq_left hi] using
      linTest (key := key) (fs := fs) (xs := xs) (arg := arg) (v := a) (u := b)
        (h := k) hi.le hn
  · rintro _ _ _ _ ⟨a,b,rfl⟩
    exact linAdvance hr
  · rintro _ _ _ _ ⟨a,b,rfl⟩
    exact linPost
  · rintro _ k ⟨a,b,rfl⟩
    refine ⟨?_,a,b,rfl⟩
    simpa only [ite_eq_right (Nat.lt_irrefl n)] using
      linTest (key := key) (fs := fs) (xs := xs) (arg := arg) (v := a) (u := b)
        (h := k) (Nat.le_refl n) hn
  · exact ⟨v,u,rfl⟩

def linNames : Names := ["x_pow_2i_minus1","x_pow_2i","k","x"]

theorem linLoop (hr : "r" ∈ keys xs) (hn : n < 64) :
    Exec key boundary fs (linRegs xs n arg v u) h (Linear.rawLoop (.var "r"))
      (fun ys _ => keys ys = linNames ++ keys xs) 101 := by
  change Exec _ _ _ _ _ (.forLoop Split.init Split.cond Split.post Split.body) _ _
  apply Exec.loop (after := Exact (linVars xs n arg 0 v u) h)
    (localPost := linInv xs n arg n)
  · exact (Exec.introOne (.num 0 (by decide))).one (by decide)
  · rintro _ _ ⟨rfl,rfl⟩
    exact linWalk hr hn
  · rintro _ _ ⟨a,b,rfl⟩
    simp [restore,linVars,linRegs,linNames,keys]

#assert_axioms linTest [propext, Classical.choice, Quot.sound] native []
#assert_axioms linWalk [propext, Classical.choice, Quot.sound] native []
#assert_axioms linLoop [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
