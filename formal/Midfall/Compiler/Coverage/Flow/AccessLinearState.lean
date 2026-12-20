import Midfall.Compiler.Coverage.Flow.AccessWindow

/-! Access invariants for the modular power loop used by quotient linearization. -/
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

/-- Only the counter and upper bound control execution of the linearization loop.
    The two modular powers can have any abstract values after each step. -/
def linRegs (xs : Vars) (n : Nat) (arg a b : Value) : Vars :=
  [("x_pow_2i_minus1",a),("x_pow_2i",b),("k",.number (word n)),("x",arg)] ++ xs

def linVars (xs : Vars) (n : Nat) (arg : Value) (i : Nat) (a b : Value) : Vars :=
  ("idx", .number (word i)) :: linRegs xs n arg a b

def linInv (xs : Vars) (n : Nat) (arg : Value) (i : Nat) (ys : Vars) (_ : Heap) : Prop :=
  ∃ a b, ys = linVars xs n arg i a b

variable {arg : Value}

theorem linAdvance (hr : "r" ∈ keys xs) :
    Exec key boundary fs (linVars xs n arg i v u) h (.block Split.body) (linInv xs n arg i) 32 := by
  apply Exec.block (after := linInv xs n arg i)
  · unfold Split.body
    apply Exec.thenSet (Free.three (n := 12) (.inr rfl)
      (Free.three (n := 4) (.inr rfl)
        (.var (by simp [keys,linVars,linRegs]) (by decide))
        (.var (by simp [keys,linVars,linRegs]) (by decide))
        (.var (by simpa [keys,linVars,linRegs] using hr) (by decide)) (by decide) (by decide))
      (.var (by simp [keys,linVars,linRegs]) (by decide))
      (.var (by simpa [keys,linVars,linRegs] using hr) (by decide)) (by decide) (by decide))
    intro a
    change Runs _ _ _ (linVars xs n arg i a u) _ _ _ _
    apply Exec.thenSet (Free.three (n := 4) (.inr rfl)
      (.var (by simp [keys,linVars,linRegs]) (by decide))
      (.var (by simp [keys,linVars,linRegs]) (by decide))
      (.var (by simpa [keys,linVars,linRegs] using hr) (by decide)) (by decide) (by decide))
    intro b
    exact (Runs.nil ⟨a,b,rfl⟩).cost (by decide)
  · rintro _ _ ⟨a,b,rfl⟩
    exact ⟨a,b,by simp [restore,linVars,linRegs]⟩

theorem linPost :
    Exec key boundary fs (linVars xs n arg i v u) h (.block Split.post)
      (linInv xs n arg (i+1)) 32 := by
  unfold Split.post
  apply Exec.block (after := Exact (linVars xs n arg (i+1) v u) h)
  · exact (Exec.setOne (Atom.plus (p := i) (q := 1) (n := 2)
      (.var rfl (by decide)) (.num 1 (by decide)) (by decide) (by decide))).one (by decide)
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨v,u,by simp [restore,linVars,linRegs]⟩

#assert_axioms linAdvance [propext, Classical.choice, Quot.sound] native []
#assert_axioms linPost [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
