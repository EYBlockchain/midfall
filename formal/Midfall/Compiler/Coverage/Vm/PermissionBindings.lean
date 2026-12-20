import Midfall.Compiler.Coverage.Vm.PermissionSimulation

/-! Local declarations and assignments track the lexical suffix, including shadowing. -/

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

theorem bindVar {init : Option Execution.Expr}
    (hd : Execution.bindVar ctx σ fuel x init = some τ) :
    Sim key cell ctx (fuel + 1) σ τ (.stmt (.letDecl [x] init)) := by
  cases init with
  | none =>
    cases hd
    intro g
    refine ⟨g,?_⟩
    intro base fs xs h n s hn
    cases n with
    | zero => omega
    | succ => exact ⟨_,_,rfl,s.saved,.cons rfl s.tracks⟩
  | some e =>
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hd
    intro g
    refine ⟨g,?_⟩
    intro base fs xs h n s hn
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v,hv,t⟩ := s.eval g ha (n := n) (by omega)
      refine ⟨(x,v)::xs,h,?_,s.saved,.cons t s.tracks⟩
      simp only [inspect,Syntax.Access.stage_succ,stage,evalStmt,hv,next_done]
      rfl

theorem assignVar (hd : Execution.assignVar ctx σ fuel x e = some τ) :
    Sim key cell ctx (fuel + 1) σ τ (.stmt (.assign [x] e)) := by
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨ms,hm,rfl⟩ := Option.map_eq_some_iff.mp rest
  intro g
  refine ⟨g,?_⟩
  intro base fs xs h n s hn
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨v,hv,t⟩ := s.eval g ha (n := n) (by omega)
    refine ⟨Permissions.set xs x v,h,?_,s.saved,s.tracks.set t hm⟩
    simp only [inspect,Syntax.Access.stage_succ,stage,evalStmt,hv,next_done]
    rfl

#assert_axioms bindVar [propext, Classical.choice, Quot.sound] native []
#assert_axioms assignVar [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission
