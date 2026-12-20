import Midfall.Compiler.Coverage.Vm.PermissionArgs

/-! Exact control flow follows from the literal relation. No field operation is treated as a control word. -/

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

theorem evaluate (r : Ready key cell ctx) (hs : Saved cell h) (g : Guard cell σ.writes)
    (ht : Tracks base σ.vars xs) (hp : Available ctx.usePow fs)
    (hr : Permissions.get base "r" = some (.number Execution.modulus)) :
    Evaluates key fs xs h ctx σ fuel := by
  induction fuel with
  | zero =>
    intro e a n he _
    contradiction
  | succ f ih =>
    intro e a n he hn
    cases n with
    | zero => omega
    | succ n =>
      cases e with
      | lit l =>
        cases he
        exact ⟨_,rfl,rfl⟩
      | var x =>
        obtain ⟨v,hv,ht⟩ := ht.get hr (x := x) (a := a) he
        refine ⟨v,?_,ht⟩
        rw [Syntax.Access.stage_succ]
        simp only [stage,evalExpr,hv]
      | builtin op es =>
        obtain ⟨as,ha,hb⟩ := Option.bind_eq_some_iff.mp he
        have hlen := builtin_length (ctx := ctx) hb
        obtain ⟨vs,hvs,t⟩ := arguments ih ha (n := n) (by omega)
        obtain ⟨v,hv,th⟩ := builtin r hs g t hb
        refine ⟨v,?_,th⟩
        rw [Syntax.Access.stage_succ]
        simp only [stage,evalExpr,hvs,next_done,hv]
      | call x es =>
        obtain ⟨as,ha,hb⟩ := Option.bind_eq_some_iff.mp he
        have hlen := helper_length (ctx := ctx) hb
        obtain ⟨vs,hvs,t⟩ := arguments ih ha (n := n) (by omega)
        obtain ⟨v,hv,th⟩ := helper (key := key) (h := h) hp (n := n) (by omega) t hb
        refine ⟨v,?_,th⟩
        rw [Syntax.Access.stage_succ]
        simp only [stage,evalExpr,hvs,next_done,hv]

theorem test (he : Evaluates key fs xs h ctx σ fuel)
    (hw : Execution.testWord ctx σ fuel e = some w) (hn : 8 * fuel + 128 ≤ n) :
    (engine key boundary n).expr fs xs h e = done [.number w] h := by
  obtain ⟨a,ha,hc⟩ := Option.bind_eq_some_iff.mp hw
  obtain ⟨v,hv,t⟩ := he ha hn
  rwa [concrete t hc] at hv

#assert_axioms evaluate [propext, Classical.choice, Quot.sound] native []
#assert_axioms test [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission
