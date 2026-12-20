import Midfall.Compiler.Optimized.Statements

/-! A bounded validator for the actual optimized Direct Yul, including
nested lexical functions, returned values, control flow and memory. Fuel
limits certificate search. The result constructs an unfuelled execution
without any purity assumptions about the declarations. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)


open Vm.Execution (popScope restore_sound)

def one (ctx : Context) (go : Runner) (fuel : Nat) (scopes : Stack) (σ : Machine) :
    Stmt → Option Machine
  | .funDef _ _ _ _ => some σ
  | .block b => (go (b :: scopes) σ (.stmts b)).map (popScope σ)
  | .letDecl [x] e => bindOne ctx go scopes σ fuel x e
  | .assign [x] e => assignOne ctx go scopes σ fuel x e
  | .exprStmt e => discard ctx go scopes σ fuel e
  | .cond e body => do
    let w ← testWord ctx go scopes σ fuel e
    if w = 0 then some σ else go scopes σ (.stmt (.block body))
  | .forLoop init e post body => do
    let mid ← go (init :: scopes) σ (.stmts init)
    (go (init :: scopes) mid (.loop e post body)).map (popScope σ)
  | _ => none

def step (ctx : Context) (go : Runner) (fuel : Nat) (scopes : Stack) (σ : Machine) :
    Code → Option Machine
  | .stmt a => one ctx go fuel scopes σ a
  | .stmts [] => some σ
  | .stmts (a :: as) => do
    let mid ← go scopes σ (.stmt a)
    go scopes mid (.stmts as)
  | .loop e post body => do
    let w ← testWord ctx go scopes σ fuel e
    if w = 0 then some σ
    else
      let mid ← go scopes σ (.stmt (.block body))
      let next ← go scopes mid (.stmt (.block post))
      go scopes next (.loop e post body)
  | _ => none

def run (ctx : Context) : Nat → Runner
  | 0 => fun _ _ _ => none
  | n+1 => step ctx (run ctx n) n

variable {c : ExternalCalls} {gas : ExternalGas} {m : Memory} {s t : EvmState}
  {outer : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)}
  {σ τ : Machine} {scopes : Stack} {go : Runner}
  {ctx : Context} {fuel : Nat}


theorem one_sound (good : Sound c gas outer m s go) (ready : Ready m s ctx.fields ctx.fixed)
    {a : Stmt} (h : Effects m s t σ.writes)
    (hr : one ctx go fuel scopes σ a = some τ) :
    Executes m s t (environment c gas outer scopes) V σ τ (.stmt a) := by
  unfold one at hr
  split at hr
  · cases hr
    exact ⟨_, Step.funDef, h⟩
  · rename_i b
    obtain ⟨mid,hmid,rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨t',he,h'⟩ := good (V := V) h hmid
    have hb := Step.block (funs := environment c gas outer scopes) (body := b) he
    rw [restore_sound] at hb
    exact ⟨t',hb,h'⟩
  · exact bindOne_sound good ready h hr
  · exact assignOne_sound good ready h hr
  · exact discard_sound good ready h hr
  · obtain ⟨w,hw,rest⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨_,hc,h'⟩ := testWord_sound (V := V) good ready h hw
    split at rest
    · rename_i hz
      cases rest
      exact ⟨_, Step.ifFalse hc hz, h'⟩
    · rename_i hn
      obtain ⟨_,he,h''⟩ := good (V := V) h' rest
      exact ⟨_, Step.ifTrue hc hn he, h''⟩
  · obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp rest
    obtain ⟨_,hi,h'⟩ := good (V := V) h ha
    obtain ⟨t',hl,h''⟩ := good (V := V) h' hb
    have hf := Step.forLoop (funs := environment c gas outer scopes) hi hl
    rw [restore_sound] at hf
    exact ⟨t',hf,h''⟩
  · contradiction

theorem step_sound (good : Sound c gas outer m s go) (ready : Ready m s ctx.fields ctx.fixed)
    (fuel : Nat) : Sound c gas outer m s (step ctx go fuel) := by
  intro V scopes σ τ t code h hr
  unfold step at hr
  split at hr
  · exact one_sound good ready h hr
  · cases hr
    exact ⟨_, Step.seqNil, h⟩
  · obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨_,he,h'⟩ := good (V := V) h ha
    obtain ⟨_,he',h''⟩ := good (V := V) h' rest
    exact ⟨_, Step.seqCons he he', h''⟩
  · obtain ⟨w,hw,rest⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨_,hc,h'⟩ := testWord_sound (V := V) good ready h hw
    split at rest
    · rename_i hz
      cases rest
      exact ⟨_, Step.loopDone hc hz,h'⟩
    · rename_i hn
      obtain ⟨a,ha,rest'⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨b,hb,hl⟩ := Option.bind_eq_some_iff.mp rest'
      obtain ⟨_,he,h''⟩ := good (V := V) h' ha
      obtain ⟨_,hp,h'''⟩ := good (V := V) h'' hb
      obtain ⟨_,hi,h''''⟩ := good (V := V) h''' hl
      exact ⟨_, Step.loopStep hc hn he (.inl rfl) hp hi,h''''⟩
  · contradiction

theorem run_sound (ready : Ready m s ctx.fields ctx.fixed) (fuel : Nat) :
    Sound c gas outer m s (run ctx fuel) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hr; contradiction
  | succ n ih => exact step_sound ih ready n

#assert_axioms run_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Optimized

