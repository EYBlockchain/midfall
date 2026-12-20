import Midfall.Compiler.Optimized.Copy
import Midfall.Compiler.Optimized.Expression

/-! Ordinary statements of a Direct gate, family or helper. A function
invoked as a statement must have no returns and may write checked cells.
Opaque caller variables are never assignable. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)


open Vm.Execution (arguments arguments_sound effect effect_sound update update_sound)

def bindOne (ctx : Context) (go : Runner) (scopes : Stack) (σ : Machine) (fuel : Nat)
    (x : String) : Option Expr → Option Machine
  | none => some {σ with vars := (x,.lit 0) :: σ.vars}
  | some e => (evaluate ctx go scopes σ fuel e).map fun v => {σ with vars := (x,v) :: σ.vars}

def assignOne (ctx : Context) (go : Runner) (scopes : Stack) (σ : Machine) (fuel : Nat)
    (x : String) (e : Expr) : Option Machine := do
  let v ← evaluate ctx go scopes σ fuel e
  (update x v σ.vars).map fun xs => {σ with vars := xs}

def copy (ctx : Context) (σ : Machine) (fuel : Nat) : List Value → Option Machine
  | [.lit dst, .lit src, .lit len] =>
    if 32*(len.toNat/32) = len.toNat ∧ len.toNat/32 ≤ fuel then
      (copyWords ctx σ.writes dst.toNat src.toNat (len.toNat / 32)).map fun ws =>
        {σ with writes := ws}
    else none
  | _ => none

def discard (ctx : Context) (go : Runner) (scopes : Stack) (σ : Machine)
    (fuel : Nat) : Expr → Option Machine
  | .builtin op args => do
    let vs ← arguments (evaluate ctx go scopes σ fuel) args
    if op = .mcopy then copy ctx σ fuel vs else effect σ op vs
  | .call fn args => do
    let vs ← arguments (evaluate ctx go scopes σ fuel) args
    let (rs,ws) ← invoke go scopes σ.writes fn vs
    match rs with
    | [] => some {σ with writes := ws}
    | _ => none
  | _ => none

variable {c : ExternalCalls} {gas : ExternalGas} {m : Memory} {s t : EvmState}
  {outer : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)}
  {σ τ : Machine} {scopes : Stack} {go : Runner}
  {ctx : Context} {fuel : Nat}


theorem bindOne_sound (good : Sound c gas outer m s go) (ready : Ready m s ctx.fields ctx.fixed)
    {x : String} {e : Option Expr} (h : Effects m s t σ.writes)
    (hr : bindOne ctx go scopes σ fuel x e = some τ) :
    Executes m s t (environment c gas outer scopes) V σ τ (.stmt (.letDecl [x] e)) := by
  cases e with
  | none =>
    cases hr
    exact ⟨_, Step.letZero, h⟩
  | some e =>
    rw [bindOne] at hr
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨_,he,h'⟩ := evaluate_sound (V := V) (ctx := ctx) good ready σ fuel h hv
    exact ⟨_, Step.letVal he rfl, h'⟩

theorem assignOne_sound (good : Sound c gas outer m s go) (ready : Ready m s ctx.fields ctx.fixed)
    {x : String} {e : Expr} (h : Effects m s t σ.writes)
    (hr : assignOne ctx go scopes σ fuel x e = some τ) :
    Executes m s t (environment c gas outer scopes) V σ τ (.stmt (.assign [x] e)) := by
  unfold assignOne at hr
  obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨xs,hxs,rfl⟩ := Option.map_eq_some_iff.mp rest
  obtain ⟨t',he,h'⟩ := evaluate_sound (V := V) (ctx := ctx) good ready σ fuel h hv
  have e := Step.assignVal (vars := [x]) he rfl
  rw [update_sound hxs] at e
  exact ⟨t',e,h'⟩

theorem copy_sound (ready : Ready m s ctx.fields ctx.fixed)
    {args : List Expr} {vs : List Value} {t₁ : EvmState}
    (ha : EvalArgs (Dialect c gas) (environment c gas outer scopes) (bindings m V σ.vars) t args
      (.vals (vs.map (Value.eval m)) t₁))
    (h : Effects m s t₁ σ.writes)
    (hr : copy ctx σ fuel vs = some τ) :
    Executes m s t (environment c gas outer scopes) V σ τ (.stmt (.exprStmt (.builtin .mcopy args))) := by
  unfold copy at hr
  split at hr
  · rename_i dst src len
    split at hr
    · rename_i hlen
      obtain ⟨out,hc,rfl⟩ := Option.map_eq_some_iff.mp hr
      have hm := copyWords_sound (ctx := ctx) ready h hc
      rw [hlen.1] at hm
      exact ⟨_, Step.exprStmt (Step.builtinOk ha rfl), hm⟩
    · contradiction
  · contradiction

theorem discard_sound (good : Sound c gas outer m s go) (ready : Ready m s ctx.fields ctx.fixed)
    {e : Expr} (h : Effects m s t σ.writes)
    (hr : discard ctx go scopes σ fuel e = some τ) :
    Executes m s t (environment c gas outer scopes) V σ τ (.stmt (.exprStmt e)) := by
  have all : Vm.Execution.ExprSound m s (environment c gas outer scopes) V σ
      (evaluate ctx go scopes σ fuel) := evaluate_sound good ready σ fuel
  unfold discard at hr
  split at hr
  · obtain ⟨vs,hvs,he⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨_,ha,h'⟩ := arguments_sound all h hvs
    split at he
    · subst_vars
      exact copy_sound ready ha h' he
    · exact effect_sound ha h' he
  · obtain ⟨vs,hvs,he⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨⟨rs,ws⟩,hi,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨_,ha,h'⟩ := arguments_sound all h hvs
    obtain ⟨_,hc,hw⟩ := invoke_sound good ha h' hi
    cases rs with
    | nil =>
      cases he
      exact ⟨_, Step.exprStmt hc, hw⟩
    | cons => contradiction
  · contradiction

#assert_axioms bindOne_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms assignOne_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms copy_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms discard_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Optimized

