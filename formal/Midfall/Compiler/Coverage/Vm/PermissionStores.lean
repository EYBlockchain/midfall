import Midfall.Compiler.Coverage.Vm.PermissionSimulation

/-! Each effect is either a pop or a disjoint, bounded word store in the final retained write log. -/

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

theorem effect (hg : Guard cell τ.writes) (he : Execution.effect σ op as = some τ) :
    Guard cell σ.writes ∧ τ.vars = σ.vars ∧ as.length ≤ 2 ∧
    ∀ {vs h}, Match as vs → Saved cell h →
      ∃ k, operate key boundary h op vs = done [] k ∧ Saved cell k := by
  unfold Execution.effect at he
  split at he
  · split at he
    · subst op
      cases he
      exact ⟨hg,rfl,by simp,fun _ hs => ⟨_,rfl,hs⟩⟩
    · contradiction
  · obtain ⟨p,hp,rest⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨u,_,hstore⟩ := Option.bind_eq_some_iff.mp rest
    split at hstore
    · rename_i ok
      obtain ⟨rfl,_⟩ := ok
      cases hstore
      have hh := hg (p.toNat,u) List.mem_cons_self
      refine ⟨fun _ hw => hg _ (List.mem_cons_of_mem _ hw),rfl,by simp,?_⟩
      intro vs h ht hs
      cases ht with
      | cons hv ht =>
        obtain rfl := concrete hv hp
        cases ht with
        | cons hw ht =>
          cases ht
          rename_i v
          exact ⟨_,by simp only [operate,opStore,ite_eq_left hh.1],hs.store hh.2 v⟩
    · contradiction
  · contradiction

theorem discard (hd : Execution.discard ctx σ fuel e = some τ) :
    Sim key cell ctx (fuel + 1) σ τ (.stmt (.exprStmt e)) := by
  cases e with
  | lit | var | call => contradiction
  | builtin op es =>
    obtain ⟨as,ha,he⟩ := Option.bind_eq_some_iff.mp hd
    intro hg
    obtain ⟨g,ht,hl,f⟩ := effect (key := key) hg he
    refine ⟨g,?_⟩
    intro base fs xs h n s hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n from by omega)
    obtain ⟨vs,hargs,t⟩ := arguments (s.eval g) ha (n := m) (by omega)
    obtain ⟨k,hk,hsk⟩ := f t s.saved
    refine ⟨xs,k,?_,hsk,ht.symm ▸ s.tracks⟩
    change (engine key boundary (m+1+1)).stmt _ _ _ _ = _
    simp only [Syntax.Access.stage_succ,stage,evalStmt,evalExpr,hargs,next_done,hk]

#assert_axioms effect [propext, Classical.choice, Quot.sound] native []
#assert_axioms discard [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission
