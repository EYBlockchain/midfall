import Midfall.Compiler.Coverage.Vm.PermissionGeometry

/-! The inline permission pass succeeds whenever the checked arithmetic trace and storage geometry hold. -/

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
  {code : Execution.Code} {go : Execution.Engine} {stmt : Execution.Stmt}
open Midfall.Generator (PlannedQuotient)
open Direct.Structured (Bindings Output)
open Execution (vkBase ySlot resultSlot)
variable {l : Vm.Plan} {z : PlannedQuotient} {B : Bindings} {O : Output}
  {o : Generator.Certified.CertOut} {d : Nat}

open Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open YulSemantics (hoist)

theorem check {G : Type} {vk : VerifyingKey FrR G}
    (hc : Execution.check fuel vk o B O = true)
    (hg : Writes.Storage o.out.plan B d)
    (hv : boundary ≤ vkBase o.out.plan)
    (hz : o.out.plan.quotient = some z)
    (hs : Saved (copied o.out.plan) h)
    (hr : Permissions.get xs "r" = some (.number Execution.modulus))
    (hp : Decider.powerCheck (.qvm o) body = true) :
    Runs (image o.out.plan) boundary [hoist evm body] xs h (Execution.program o)
      (Same xs) (8 * Execution.allowance fuel o z + 128) := by
  cases hgs : Direct.compileGates vk.cs vk.cs.gates.toList with
  | none => simp [Execution.check,hz,hgs] at hc
  | some gs =>
    simp only [Execution.check,hz,hgs] at hc
    split at hc
    · rename_i ws he
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
      intro n hn
      obtain ⟨k,hk,_⟩ := run (ready hg hv (Execution.usePow o) z) hs hr (Available.top hp)
        he (guard hc.1.1.2 hv) hn
      exact .inr ⟨xs,k,hk,rfl⟩
    · contradiction

#assert_axioms check [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission
