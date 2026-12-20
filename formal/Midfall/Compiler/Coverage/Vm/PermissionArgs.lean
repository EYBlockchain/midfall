import Midfall.Compiler.Coverage.Vm.PermissionBuiltin
import Midfall.Compiler.Coverage.Vm.PermissionPow

/-! Argument evaluation preserves the heap and consumes additive fuel in the checked arity. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage.Permission

open Midfall Midfall.Yul
open YulSemantics.EVM
open Permissions
open Syntax.Access (Saved Away Finishes Same Runs payload next_done)
open Midfall.CheckedGenerator.Vm

variable {key : Option (List UInt8)} {fs : Funs} {base xs ys : Vars} {h k : Heap}
  {cell : Cell} {ctx : Execution.Context} {σ τ μ : Execution.Machine}
  {vs : Values} {v u : Value} {a b c : Execution.Value} {w : U256}
  {ls ms : Execution.Locals} {x : String} {e : Execution.Expr}
  {n m p fuel : Nat} {body : Execution.Block} {ws : Execution.Cells}
  {op : Execution.Opcode} {as : List Execution.Value} {es : List Execution.Expr}

def Evaluates (key : Option (List UInt8)) (fs : Funs) (xs : Vars) (h : Heap)
    (ctx : Execution.Context) (σ : Execution.Machine) (fuel : Nat) : Prop :=
  ∀ {e a n}, Execution.evaluate ctx σ fuel e = some a → 8 * fuel + 128 ≤ n →
    ∃ v, (engine key boundary n).expr fs xs h e = done [v] h ∧ Holds a v

theorem arguments (he : Evaluates key fs xs h ctx σ fuel)
    (ha : Execution.arguments (Execution.evaluate ctx σ fuel) es = some as)
    (hn : 8 * fuel + 128 + as.length ≤ n) :
    ∃ vs, (engine key boundary n).args fs xs h es = done vs h ∧ Match as vs := by
  induction es generalizing n as with
  | nil =>
    cases ha
    cases n with
    | zero => omega
    | succ => exact ⟨[],rfl,.nil⟩
  | cons e es ih =>
    obtain ⟨tail,ht,rest⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨head,hh,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    cases n with
    | zero => omega
    | succ n =>
      rw [List.length_cons] at hn
      obtain ⟨vs,hvs,ts⟩ := ih ht (n := n) (by omega)
      obtain ⟨v,hv,t⟩ := he hh (n := n) (by omega)
      refine ⟨v::vs,?_,.cons t ts⟩
      rw [Syntax.Access.stage_succ]
      simp only [stage,evalArgs,hvs,next_done,hv]

theorem helper_length (hb : Execution.helper ctx.usePow x as = some a) :
    as.length ≤ 1 := by
  match as with
  | [] | [_] => simp
  | _::_::_ => contradiction

theorem helper (hp : Available ctx.usePow fs) (hn : 16 ≤ n) (ht : Match as vs)
    (hb : Execution.helper ctx.usePow x as = some a) :
    ∃ z, applyFun (engine key boundary n) fs x vs h = done [z] h ∧ Holds a z := by
  cases ht with
  | nil => contradiction
  | cons hv t =>
    cases t with
    | cons => contradiction
    | nil =>
      rw [Execution.helper] at hb
      split at hb
      · rename_i hpow
        rw [hpow.1] at hp
        rw [hpow.2]
        cases hb
        exact ⟨_,hp.apply hn,trivial⟩
      · contradiction

#assert_axioms arguments [propext, Classical.choice, Quot.sound] native []
#assert_axioms helper_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms helper [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission
