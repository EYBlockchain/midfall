import Midfall.Compiler.Optimized.Call

/-! Expression-level helper calls. A call such as q_pow5 or sum_exprs
must return one value and leave the write log unchanged. The checker
still accounts for the actual memory watermark and reads. Procedures
with stores are executed separately as statements. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)


open Vm.Execution (ExprSound arguments arguments_sound builtin builtin_sound)

def pureResult (ws : Cells) : List Value × Cells → Option Value
  | ([v],ws') => if ws = ws' then some v else none
  | _ => none

def evaluate (ctx : Context) (go : Runner) (scopes : Stack) (σ : Machine) :
    Nat → Expr → Option Value
  | 0, _ => none
  | _ + 1, .lit lit => some (.lit (litValue lit))
  | _ + 1, .var x => localValue σ.vars x
  | n + 1, .call fn args => do
    let vs ← arguments (evaluate ctx go scopes σ n) args
    let p ← invoke go scopes σ.writes fn vs
    pureResult σ.writes p
  | n + 1, .builtin op args => do
    let vs ← arguments (evaluate ctx go scopes σ n) args
    builtin ctx.fields ctx.fixed σ.writes op vs

def testWord (ctx : Context) (go : Runner) (scopes : Stack) (σ : Machine)
    (fuel : Nat) (e : Expr) : Option U256 := do
  let v ← evaluate ctx go scopes σ fuel e
  v.concrete

variable {c : ExternalCalls} {gas : ExternalGas} {m : Memory} {s t : EvmState}
  {outer : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)}
  {σ τ : Machine} {scopes : Stack} {go : Runner}
  {ctx : Context} {fuel : Nat}


theorem pureResult_ok {ws : Cells} {p : List Value × Cells} {v : Value}
    (hp : pureResult ws p = some v) : p = ([v],ws) := by
  unfold pureResult at hp
  split at hp
  · split at hp
    · cases hp
      subst_vars
      rfl
    · contradiction
  · contradiction

theorem evaluate_sound (good : Sound c gas outer m s go) (ready : Ready m s ctx.fields ctx.fixed)
    (σ : Machine) (fuel : Nat) :
    ExprSound m s (environment c gas outer scopes) V σ (evaluate ctx go scopes σ fuel) := by
  induction fuel with
  | zero =>
    intro e v t h hr
    contradiction
  | succ n ih =>
    intro e v t h hr
    cases e with
    | lit l =>
      cases hr
      exact ⟨_, Step.lit, h⟩
    | var x => exact ⟨_, Step.var (localValue_sound hr), h⟩
    | builtin op args =>
      rw [evaluate] at hr
      obtain ⟨vs, hvs, hop⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨_, hargs, h'⟩ := arguments_sound ih h hvs
      obtain ⟨_, hb, h''⟩ := builtin_sound (c := c) (gas := gas) ready h' hop
      exact ⟨_, Step.builtinOk hargs hb, h''⟩
    | call fn args =>
      rw [evaluate] at hr
      obtain ⟨vs, hvs, hfn⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨p,hi,hp⟩ := Option.bind_eq_some_iff.mp hfn
      rw [pureResult_ok hp] at hi
      obtain ⟨_, hargs, h'⟩ := arguments_sound ih h hvs
      exact invoke_sound good hargs h' hi

theorem testWord_sound (good : Sound c gas outer m s go) (ready : Ready m s ctx.fields ctx.fixed)
    {e : Expr} {w : U256} (h : Effects m s t σ.writes)
    (hr : testWord ctx go scopes σ fuel e = some w) :
    ∃ t', EvalExpr (Dialect c gas) (environment c gas outer scopes) (bindings m V σ.vars) t e
      (.vals [w] t') ∧ Effects m s t' σ.writes := by
  unfold testWord at hr
  obtain ⟨v, hv, hw⟩ := Option.bind_eq_some_iff.mp hr
  rw [← Value.concrete_eval hw m]
  exact evaluate_sound good ready σ fuel h hv

#assert_axioms evaluate_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms testWord_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Optimized

