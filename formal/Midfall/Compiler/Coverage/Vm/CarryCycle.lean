import Midfall.Compiler.Coverage.Vm.CarrySteps

/-! Bound each counted loop by its concrete number of iterations and a uniform local step bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace Midfall.CheckedGenerator.Coverage.Permission.Carry

open Midfall Midfall.Yul
open Source (Body)
open Scope (S E)
open YulSemantics.EVM
open YulSemantics (lookupFun hoist)
open Permissions
open Syntax.Access
open Direct (word num)
open Accumulator (shiftDecl sentinelDecl packingDecl coordDecl pointDecl validateDecl)
open Midfall.Lowering.GenAst (yvar yop ylit ycall ylet yset yexpr yif yblock)
variable {key : Option (List UInt8)} {fs parent : Funs} {whole b : Body}
  {l : Vm.Plan} {i d p q n m : Nat} {xs ys : Vars} {vs : Values} {h k : Heap}
  {v u : Value} {src : U256} {cell : Cell} {s : S} {e : E}
  {x : String} {post : Vars → Heap → Prop}
  {ns : List String} {es : List E} {ws : Values} {zs : Vars}
  {P : Heap → Prop} {α : Type}

def Cycle (key : Option (List UInt8)) (fs : Funs)
    (c : E × Body × Body) (env next : Nat → Vars) (size : Nat) : Prop :=
  (∀ j, j ≤ size → ∀ m h, (engine key boundary (m+24)).expr fs (env j) h c.1 =
    done [.number (if j < size then 1 else 0)] h) ∧
  (∀ j, j < size → ∀ P, One P key fs (env j) (.block c.2.2) (next j) 24) ∧
  (∀ j, j < size → ∀ P, One P key fs (next j) (.block c.2.1) (env (j+1)) 24)

variable {c : E × Body × Body} {env after : Nat → Vars} {size : Nat}

theorem Cycle.run (hc : Cycle key fs c env after size)
    {j : Nat} (hj : j ≤ size) (hn : 25 + (size-j) ≤ n) :
    (engine key boundary n).loop fs (env j) h c.1 c.2.1 c.2.2 = done (env size) h := by
  induction n generalizing j h with
  | zero => omega
  | succ n ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 24 ≤ n from by omega)
    rw [stage_succ]
    simp only [stage,evalLoop,hc.1 j hj,next_done]
    by_cases hj' : j < size
    · obtain ⟨k,hk,hk'⟩ := hc.2.1 j hj' (· = h) (m+24) (by omega) (h := h) rfl
      change k = h at hk'
      subst k
      obtain ⟨t,hl,hl'⟩ := hc.2.2 j hj' (· = h) (m+24) (by omega) (h := h) rfl
      change t = h at hl'
      subst t
      have ht := ih (h := h) (j := j+1) hj' (by omega)
      simp [hj',hk,hl,next_done,ht]
    · have hjs : j = size := by omega
      subst j
      simp

theorem Cycle.start {init : Body} (hc : Cycle key (hoist evm init :: fs) c env after size)
    (hi : ∀ m h, (engine key boundary (m+d)).stmts (hoist evm init :: fs) xs h init =
      done (env 0) h)
    (hr : restore xs (env size) = ys) (hd : 25 + size ≤ d) :
    One P key fs xs (.forLoop init c.1 c.2.1 c.2.2) ys (d+1) := by
  apply One.pure
  intro m h
  change (engine key boundary (m+d+1)).stmt _ _ _ _ = _
  have hx := hc.run (h := h) (j := 0) (Nat.zero_le _) (n := m+d) (by omega)
  rw [stage_succ]
  simp only [stage,evalStmt,trim,hi,next_done,hx,hr]

#assert_axioms Cycle.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Cycle.run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
