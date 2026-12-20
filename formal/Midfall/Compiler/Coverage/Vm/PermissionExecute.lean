import Midfall.Compiler.Coverage.Vm.PermissionBindings
import Midfall.Compiler.Coverage.Vm.PermissionStores
import Midfall.Compiler.Coverage.Vm.PermissionBlocks
import Midfall.Compiler.Coverage.Vm.PermissionBranches
import Midfall.Compiler.Coverage.Vm.PermissionIteration

/-! Any symbolic quotient execution satisfying the checked boundary has a permission run, with exactly restored outer locals. -/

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

theorem one (ih : Preserved key cell ctx fuel go)
    (hd : Execution.one ctx go σ fuel stmt = some τ) :
    Sim key cell ctx (fuel + 1) σ τ (.stmt stmt) := by
  unfold Execution.one at hd
  split at hd
  · cases hd
    intro g
    refine ⟨g,?_⟩
    intro base fs xs h n s hb
    cases n with
    | zero => omega
    | succ => exact ⟨_,_,rfl,s.saved,s.tracks⟩
  · exact block ih hd
  · exact bindVar hd
  · exact assignVar hd
  · exact discard hd
  · exact conditional ih hd
  · exact dispatch ih hd
  · exact start ih hd
  · contradiction

theorem step (ih : Preserved key cell ctx fuel go) :
    Preserved key cell ctx (fuel+1) (Execution.step ctx go fuel) := by
  intro σ τ code hd
  unfold Execution.step at hd
  split at hd
  · exact one ih hd
  · cases hd
    intro g
    refine ⟨g,?_⟩
    intro base fs xs h n s hb
    cases n with
    | zero => omega
    | succ => exact ⟨_,_,rfl,s.saved,s.tracks⟩
  · obtain ⟨mid,hm,rest⟩ := Option.bind_eq_some_iff.mp hd
    intro g
    obtain ⟨gm,tail⟩ := ih rest g
    obtain ⟨gs,head⟩ := ih hm gm
    refine ⟨gs,?_⟩
    intro base fs xs h n s hb
    cases n with
    | zero => omega
    | succ n =>
      have bound : 8 * fuel + 128 ≤ n := by omega
      obtain ⟨ys,k,hk,hs,t⟩ := head s bound
      obtain ⟨zs,l,hz,hr,u⟩ := tail (s.resume hs t) bound
      refine ⟨zs,l,?_,hr,u⟩
      simp only [inspect] at hk hz
      simp only [inspect,Syntax.Access.stage_succ,stage,evalStmts,hk,next_done,hz]
  · exact iteration ih hd
  · contradiction

theorem execute :
    Preserved key cell ctx fuel (Execution.execute ctx fuel) := by
  induction fuel with
  | zero =>
    intro σ τ code h
    contradiction
  | succ f ih => exact step ih

theorem run {enabled : Bool} {fields : Execution.Cells} {fixed : Execution.Constants}
    (r : Ready key cell ⟨enabled,fields,fixed⟩) (hs : Saved cell h)
    (hr : Permissions.get xs "r" = some (.number Execution.modulus))
    (hp : Available enabled fs)
    (he : Execution.run enabled fuel fields fixed body = some ws)
    (g : Guard cell ws) (hb : 8 * fuel + 128 ≤ n) :
    ∃ k, (engine key boundary n).stmts fs xs h body = done xs k ∧ Saved cell k := by
  unfold Execution.run at he
  split at he
  · rename_i actual hex
    cases he
    obtain ⟨_,f⟩ := execute (key := key) hex g
    obtain ⟨ys,k,hk,hsk,t⟩ := f ⟨r,hr,hp,hs,.nil⟩ hb
    cases t
    exact ⟨_,hk,hsk⟩
  · contradiction

#assert_axioms one [propext, Classical.choice, Quot.sound] native []
#assert_axioms step [propext, Classical.choice, Quot.sound] native []
#assert_axioms execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission
