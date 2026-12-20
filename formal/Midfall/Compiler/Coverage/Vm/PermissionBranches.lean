import Midfall.Compiler.Coverage.Vm.PermissionSimulation

/-! The permission checker follows the same concrete conditions and switch arms as the symbolic execution. -/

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

theorem conditional (ih : Preserved key cell ctx fuel go)
    (hd : Execution.conditional ctx go σ fuel e body = some τ) :
    Sim key cell ctx (fuel + 1) σ τ (.stmt (.cond e body)) := by
  obtain ⟨w,hw,rest⟩ := Option.bind_eq_some_iff.mp hd
  intro g
  split at rest
  · subst w
    cases rest
    refine ⟨g,?_⟩
    intro base fs xs h n s hb
    cases n with
    | zero => omega
    | succ n =>
      have he := test (s.eval g) hw (n := n) (by omega)
      refine ⟨_,_,?_,s.saved,s.tracks⟩
      simp only [inspect,Syntax.Access.stage_succ,stage,evalStmt,he,next_done]
      rfl
  · rename_i hn
    obtain ⟨gs,run⟩ := ih rest g
    refine ⟨gs,?_⟩
    intro base fs xs h n s hb
    cases n with
    | zero => omega
    | succ n =>
      have he := test (s.eval gs) hw (n := n) (by omega)
      obtain ⟨ys,k,hk,hs,t⟩ := run s (n := n) (by omega)
      refine ⟨ys,k,?_,hs,t⟩
      rw [inspect] at hk
      simp only [inspect,Syntax.Access.stage_succ,stage,evalStmt,he,next_done,onTrue,
        Permissions.test,decide_eq_true hn,hk]

theorem dispatch {cs : List (YulSemantics.Literal × Execution.Block)}
    {d : Option Execution.Block} (ih : Preserved key cell ctx fuel go)
    (hd : Execution.dispatch ctx go σ fuel e cs d = some τ) :
    Sim key cell ctx (fuel + 1) σ τ (.stmt (.switch e cs d)) := by
  obtain ⟨w,hw,rest⟩ := Option.bind_eq_some_iff.mp hd
  intro g
  obtain ⟨gs,run⟩ := ih rest g
  refine ⟨gs,?_⟩
  intro base fs xs h n s hb
  cases n with
  | zero => omega
  | succ n =>
    have he := test (s.eval gs) hw (n := n) (by omega)
    obtain ⟨ys,k,hk,hs,t⟩ := run s (n := n) (by omega)
    refine ⟨ys,k,?_,hs,t⟩
    rw [inspect] at hk
    simp only [inspect,Syntax.Access.stage_succ,stage,evalStmt,he,next_done,hk]

#assert_axioms conditional [propext, Classical.choice, Quot.sound] native []
#assert_axioms dispatch [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission
