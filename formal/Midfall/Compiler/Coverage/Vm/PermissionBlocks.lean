import Midfall.Compiler.Coverage.Vm.PermissionSimulation

/-! Opening a block or loop scope preserves the checked helper and restores the tracked local suffix. -/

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

theorem block (ih : Preserved key cell ctx fuel go)
    (hd : Execution.block go σ body = some τ) :
    Sim key cell ctx (fuel + 1) σ τ (.stmt (.block body)) := by
  unfold Execution.block at hd
  split at hd
  · rename_i hn
    obtain ⟨mid,hm,rfl⟩ := Option.map_eq_some_iff.mp hd
    intro g
    obtain ⟨gs,run⟩ := ih hm g
    refine ⟨gs,?_⟩
    intro base fs xs h n s hb
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨ys,k,hk,hs,t⟩ := run (s.extend hn) (n := n) (by omega)
      refine ⟨_,_,?_,hs,s.tracks.restore t⟩
      rw [inspect] at hk
      simp only [inspect,Syntax.Access.stage_succ,stage,evalStmt,trim,hk,next_done]
  · contradiction

theorem start {init post : Execution.Block} (ih : Preserved key cell ctx fuel go)
    (hd : Execution.start go σ init e post body = some τ) :
    Sim key cell ctx (fuel + 1) σ τ (.stmt (.forLoop init e post body)) := by
  unfold Execution.start at hd
  split at hd
  · rename_i hn
    obtain ⟨mid,hm,rest⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨last,hf,rfl⟩ := Option.map_eq_some_iff.mp rest
    intro g
    obtain ⟨gm,loop⟩ := ih hf g
    obtain ⟨gs,run⟩ := ih hm gm
    refine ⟨gs,?_⟩
    intro base fs xs h n s hb
    cases n with
    | zero => omega
    | succ n =>
      have sx := s.extend hn
      obtain ⟨ys,k,hk,hs,t⟩ := run sx (n := n) (by omega)
      obtain ⟨zs,l,hl,hr,u⟩ := loop (sx.resume hs t) (n := n) (by omega)
      refine ⟨_,_,?_,hr,s.tracks.restore u⟩
      simp only [inspect] at hk hl
      simp only [inspect,Syntax.Access.stage_succ,stage,evalStmt,trim,hk,next_done,hl]
  · contradiction

#assert_axioms block [propext, Classical.choice, Quot.sound] native []
#assert_axioms start [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission
