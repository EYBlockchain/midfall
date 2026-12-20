import Midfall.Compiler.VmExecution.Pow
import Midfall.Compiler.VmExecution.Bindings

/-!
A successful symbolic evaluation entails a normal Yul evaluation for
every concrete memory satisfying the inputs. Arguments are visited from
right to left. Reads can increase the memory watermark at any nesting depth.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm.Execution

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)

structure Context where
  usePow : Bool
  fields : Cells
  fixed : Constants

structure Machine where
  vars : Locals
  writes : Cells

def arguments (f : Expr → Option Value) : List Expr → Option (List Value)
  | [] => some []
  | e :: es => do
    let vs ← arguments f es
    let v ← f e
    pure (v :: vs)

def helper (usePow : Bool) (fn : String) : List Value → Option Value
  | [x] => if usePow = true ∧ fn = "q_pow5" then some (Pow.value x) else none
  | _ => none

def evaluate (ctx : Context) (σ : Machine) : Nat → Expr → Option Value
  | 0, _ => none
  | _ + 1, .lit lit => some (.lit (litValue lit))
  | _ + 1, .var x => get x σ.vars
  | n + 1, .call fn args => do
    let vs ← arguments (evaluate ctx σ n) args
    helper ctx.usePow fn vs
  | n + 1, .builtin op args => do
    let vs ← arguments (evaluate ctx σ n) args
    builtin ctx.fields ctx.fixed σ.writes op vs

variable {c : ExternalCalls} {gas : ExternalGas}

structure Preconditions (ctx : Context) (m : Memory) (s : EvmState)
    (funs : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas)) : Prop where
  ready : Ready m s ctx.fields ctx.fixed
  available : Pow.Available ctx.usePow funs
  mod : VEnv.get V "r" = some modulus

def ExprSound (m : Memory) (s : EvmState) (funs : FunEnv (Dialect c gas))
    (V : VEnv (Dialect c gas)) (σ : Machine) (f : Expr → Option Value) : Prop :=
  ∀ {e v t}, Effects m s t σ.writes → f e = some v →
    ∃ t', EvalExpr (Dialect c gas) funs (bindings m V σ.vars) t e (.vals [v.eval m] t') ∧
      Effects m s t' σ.writes

variable {ctx : Context} {m : Memory} {s t : EvmState} {funs : FunEnv (Dialect c gas)}
  {V : VEnv (Dialect c gas)} {σ : Machine} {f : Expr → Option Value}

theorem arguments_sound (good : ExprSound m s funs V σ f)
    {es : List Expr} {vs : List Value} (h : Effects m s t σ.writes)
    (hr : arguments f es = some vs) :
    ∃ t', EvalArgs (Dialect c gas) funs (bindings m V σ.vars) t es
      (.vals (vs.map (Value.eval m)) t') ∧ Effects m s t' σ.writes := by
  induction es generalizing vs with
  | nil =>
    cases hr
    exact ⟨_, Step.argsNil, h⟩
  | cons e es ih =>
    rw [arguments] at hr
    obtain ⟨ws, hws, rest⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨v, hv, hv'⟩ := Option.bind_eq_some_iff.mp rest
    cases hv'
    obtain ⟨_, he, h'⟩ := ih hws
    obtain ⟨_, he', h''⟩ := good h' hv
    exact ⟨_, Step.argsCons he he', h''⟩

theorem evaluate_sound (pre : Preconditions ctx m s funs V) (σ : Machine) (fuel : Nat) :
    ExprSound m s funs V σ (evaluate ctx σ fuel) := by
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
    | var x =>
      exact ⟨_, Step.var (get_sound pre.mod hr), h⟩
    | builtin op args =>
      rw [evaluate] at hr
      obtain ⟨vs, hvs, hop⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨_, hargs, h'⟩ := arguments_sound ih h hvs
      obtain ⟨_, builtin, h''⟩ := builtin_sound (c := c) (gas := gas) pre.ready h' hop
      exact ⟨_, Step.builtinOk hargs builtin, h''⟩
    | call fn args =>
      rw [evaluate] at hr
      obtain ⟨vs, hvs, hfn⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨_, hargs, h'⟩ := arguments_sound ih h hvs
      unfold helper at hfn
      split at hfn
      · rename_i x
        split at hfn
        · rename_i hlookup
          obtain ⟨hp,rfl⟩ := hlookup
          cases hfn
          rw [Pow.value_eval]
          have ha := pre.available
          rw [hp] at ha
          exact ⟨_, Pow.call ha hargs, h'⟩
        · contradiction
      · contradiction

def testWord (ctx : Context) (σ : Machine) (fuel : Nat) (e : Expr) : Option U256 := do
  let v ← evaluate ctx σ fuel e
  v.concrete

theorem testWord_sound (pre : Preconditions ctx m s funs V)
    {e : Expr} {w : U256} {fuel : Nat} (h : Effects m s t σ.writes)
    (hr : testWord ctx σ fuel e = some w) :
    ∃ t', EvalExpr (Dialect c gas) funs (bindings m V σ.vars) t e (.vals [w] t') ∧
      Effects m s t' σ.writes := by
  unfold testWord at hr
  obtain ⟨v, hv, hw⟩ := Option.bind_eq_some_iff.mp hr
  rw [← Value.concrete_eval hw m]
  exact evaluate_sound pre σ fuel h hv

#assert_axioms evaluate_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms testWord_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm.Execution
