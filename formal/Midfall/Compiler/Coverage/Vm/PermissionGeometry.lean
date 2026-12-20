import Midfall.Compiler.Coverage.Vm.PermissionExecute
import Midfall.Compiler.Coverage.Vm.Geometry

/-! The key image supplies every concrete read window. Geometry confines symbolic reads and all writes to the allocated arena. -/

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

def image (l : Vm.Plan) : Option (List UInt8) := some l.vk.runtimeBytes.data.toList

def copied (l : Vm.Plan) : Cell := payload (vkBase l) l.vk.len

theorem ready (g : Writes.Storage l B d) (hv : boundary ≤ vkBase l)
    (enabled : Bool) (z : PlannedQuotient) :
    Ready (image l) (copied l)
      ⟨enabled, Execution.inputFields l B, Execution.windows l z⟩ := by
  have h₁ := g.first
  have h₂ := g.second
  have h₃ := g.result
  have h₄ := g.selectors
  have h₅ := g.state
  have h₆ := g.stack
  have h₇ := g.top.2.2.2
  constructor
  · intro p t ht
    refine .inr (.inr (.inr ?_))
    rcases List.mem_cons.mp ht with eq | ht
    · have hp : p = ySlot l := congrArg Prod.fst eq
      omega
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp ht
    have hp : q = p := congrArg Prod.fst eq
    have := g.input q hq
    omega
  · intro p w hw
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp hw
    cases eq
    have hlen : i+32 ≤ l.vk.len := of_decide_eq_true (List.mem_filter.mp hi).2
    refine ⟨.inr (.inr (.inr (by omega))),?_,?_⟩
    · change vkBase l ≤ vkBase l + i ∧ vkBase l + i + 32 ≤ vkBase l + l.vk.len
      omega
    · change wordFrom l.vk.runtimeBytes.data.toList (1 + (vkBase l + i - vkBase l)) =
        Execution.window l.vk i
      rw [Nat.add_sub_cancel_left,Execution.window_runtime]

theorem guard (g : Execution.Safe l B ws) (hv : boundary ≤ vkBase l) :
    Guard (copied l) ws := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_,_,hw⟩ := g
  intro s hs
  have := hw s hs
  refine ⟨.inr (.inr (by omega)),.inl ?_⟩
  change vkBase l + l.vk.len ≤ s.1
  omega

#assert_axioms ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms guard [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission
