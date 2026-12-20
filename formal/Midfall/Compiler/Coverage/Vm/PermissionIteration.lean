import Midfall.Compiler.Coverage.Vm.PermissionSimulation

/-! Check every iteration with the budget inherited from quotient execution, including the final test. -/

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

theorem iteration {post : Execution.Block} (ih : Preserved key cell ctx fuel go)
    (hd : Execution.iteration ctx go σ fuel e post body = some τ) :
    Sim key cell ctx (fuel + 1) σ τ (.loop e post body) := by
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
      simp only [inspect,Syntax.Access.stage_succ,stage,evalLoop,he,next_done,ite_true]
  · rename_i hn
    obtain ⟨mid,hm,rest'⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨last,hf,hl⟩ := Option.bind_eq_some_iff.mp rest'
    obtain ⟨gl,loop⟩ := ih hl g
    obtain ⟨gm,step⟩ := ih hf gl
    obtain ⟨gs,run⟩ := ih hm gm
    refine ⟨gs,?_⟩
    intro base fs xs h n s hb
    cases n with
    | zero => omega
    | succ n =>
      have he := test (s.eval gs) hw (n := n) (by omega)
      have bound : 8 * fuel + 128 ≤ n := by omega
      obtain ⟨ys,k,hk,hs,t⟩ := run s bound
      obtain ⟨zs,l,hz,hr,u⟩ := step (s.resume hs t) bound
      obtain ⟨vs,m,hv,hq,v⟩ := loop (s.resume hr u) bound
      refine ⟨vs,m,?_,hq,v⟩
      simp only [inspect] at hk hz hv
      simp only [inspect,Syntax.Access.stage_succ,stage,evalLoop,he,next_done,
        ite_eq_right hn,hk,hz,hv]

#assert_axioms iteration [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission
