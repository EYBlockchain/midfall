import Midfall.Compiler.VmExecution.Control

/-!
Executable translation validation of a complete quotient block. The fuel
bounds proof search only. The derived big-step relation is unfuelled, over
the original AST, with arbitrary external oracles. Failure, unsupported
instructions and symbolic branches cannot establish the theorem.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm.Execution

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)

def one (ctx : Context) (go : Engine) (σ : Machine) (fuel : Nat) : Stmt → Option Machine
  | .funDef _ _ _ _ => some σ
  | .block b => block go σ b
  | .letDecl [x] e => bindVar ctx σ fuel x e
  | .assign [x] e => assignVar ctx σ fuel x e
  | .exprStmt e => discard ctx σ fuel e
  | .cond e b => conditional ctx go σ fuel e b
  | .switch e cases dflt => dispatch ctx go σ fuel e cases dflt
  | .forLoop init e post body => start go σ init e post body
  | _ => none

def step (ctx : Context) (go : Engine) (fuel : Nat) (σ : Machine) : Code → Option Machine
  | .stmt a => one ctx go σ fuel a
  | .stmts [] => some σ
  | .stmts (a :: as) => do
    let mid ← go σ (.stmt a)
    go mid (.stmts as)
  | .loop e post body => iteration ctx go σ fuel e post body
  | _ => none

def execute (ctx : Context) : Nat → Engine
  | 0 => fun _ _ => none
  | fuel + 1 => step ctx (execute ctx fuel) fuel

/-- Return every write, newest first. No caller variable may be updated or
    newly bound upon normal completion. -/
def run (usePow : Bool) (fuel : Nat) (fields : Cells) (fixed : Constants) (b : Block) :
    Option Cells :=
  match execute ⟨usePow,fields,fixed⟩ fuel ⟨[],[]⟩ (.stmts b) with
  | some ⟨[],ws⟩ => some ws
  | _ => none

variable {c : ExternalCalls} {gas : ExternalGas} {ctx : Context} {m : Memory}
  {s t : EvmState} {V : VEnv (Dialect c gas)} {go : Engine} {funs : FunEnv (Dialect c gas)}
  {σ τ : Machine} {fuel : Nat}

theorem one_sound (good : EngineSound ctx m s V go) (pre : Preconditions ctx m s funs V)
    {a : Stmt} (h : Effects m s t σ.writes) (hr : one ctx go σ fuel a = some τ) :
    Executes m s t funs V σ τ (.stmt a) := by
  unfold one at hr
  split at hr
  · cases hr
    exact ⟨_, Step.funDef, h⟩
  · exact block_sound good pre h hr
  · exact bindVar_sound pre h hr
  · exact assignVar_sound pre h hr
  · exact discard_sound pre h hr
  · exact conditional_sound good pre h hr
  · exact dispatch_sound good pre h hr
  · exact start_sound good pre h hr
  · contradiction

theorem step_sound (good : EngineSound ctx m s V go) (fuel : Nat) :
    EngineSound ctx m s V (step ctx go fuel) := by
  intro funs σ τ t code pre h hr
  unfold step at hr
  split at hr
  · exact one_sound good pre h hr
  · cases hr
    exact ⟨_, Step.seqNil, h⟩
  · obtain ⟨_,hmid,rest⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨_,he,h'⟩ := good pre h hmid
    obtain ⟨_,he',h''⟩ := good pre h' rest
    exact ⟨_, Step.seqCons he he', h''⟩
  · exact iteration_sound good pre h hr
  · contradiction

theorem execute_sound (fuel : Nat) : EngineSound ctx m s V (execute ctx fuel) := by
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ hr
    contradiction
  | succ n ih => exact step_sound ih n

variable {usePow : Bool} {fields ws : Cells} {fixed : Constants} {b : Block}

theorem run_sound (hrun : run usePow fuel fields fixed b = some ws)
    (funs : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas)) (m : Memory) (s : EvmState)
    (mod : VEnv.get V "r" = some modulus) (ready : Ready m s fields fixed)
    (pow : Pow.Available usePow funs) :
    ∃ t, ExecStmts (Dialect c gas) funs V s b V t .normal ∧ Effects m s t ws := by
  unfold run at hrun
  split at hrun
  · rename_i actual hex
    cases hrun
    have pre : Preconditions ⟨usePow,fields,fixed⟩ m s funs V := ⟨ready,pow,mod⟩
    exact execute_sound fuel pre (Effects.initial _ _) hex
  · contradiction

theorem run_plain (hrun : run false fuel fields fixed b = some ws)
    (funs : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas)) (m : Memory) (s : EvmState)
    (mod : VEnv.get V "r" = some (BitVec.ofNat 256 r)) (ready : Ready m s fields fixed) :
    ∃ t, ExecStmts (Dialect c gas) funs V s b V t .normal ∧ Effects m s t ws :=
  run_sound hrun funs V m s mod ready (by intro hp; contradiction)

theorem run_all (hrun : run usePow fuel fields fixed b = some ws)
    (hc : c.Functional) (hg : gas.Functional)
    (mod : VEnv.get V "r" = some modulus) (ready : Ready m s fields fixed)
    (pow : Pow.Available usePow funs) {W : VEnv (Dialect c gas)} {o : YulSemantics.Outcome}
    (runYul : ExecStmts (Dialect c gas) funs V s b W t o) :
    W = V ∧ o = .normal ∧ Effects m s t ws := by
  obtain ⟨_,he,h'⟩ := run_sound hrun funs V m s mod ready pow
  obtain ⟨rfl,rfl,rfl⟩ := ExecStmts.det (dialect_deterministic hc hg) runYul he
  exact ⟨rfl,rfl,h'⟩

#assert_axioms execute_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_plain [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_all [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm.Execution
