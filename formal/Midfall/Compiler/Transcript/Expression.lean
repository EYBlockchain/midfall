import Midfall.Compiler.Transcript.Operations

/-! Pure expression evaluation follows Yul's right-to-left argument order
and allows memory reads to advance the active word count. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parser

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3 Midfall.LoweringV3.TranscriptRows
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Midfall.CheckedGenerator.Solidity

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV3.VkWindow (wordFrom_cdWord)
open Direct (num word number_eval)
open Vm.Execution (Opcode Expr Stmt Block Code)

def args (f : Expr → Option Val) : List Expr → Option (List Val)
  | [] => some []
  | e :: es => do
    let vs ← args f es
    let v ← f e
    pure (v :: vs)

def eval (σ : Vars) : Nat → Expr → Option Val
  | 0, _ => none
  | _+1, .lit l => some (.atom (.lit (litValue l)))
  | _+1, .var x => (get x σ).map Val.atom
  | n+1, .builtin op es => do
    let vs ← args (eval σ n) es
    operation op vs
  | _+1, .call _ _ => none

def ExprSound {c : ExternalCalls} {gas : ExternalGas} (cd : Bytes) (funs : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas))
    (σ : Vars) (f : Expr → Option Val) : Prop :=
  ∀ {e v s}, Env cd s → f e = some v → ∃ t, EvalExpr (Dialect c gas) funs (bindings cd V σ)
    s e (.vals [v.value cd s.memory] t) ∧ Same s t s.memory

variable {c : ExternalCalls} {gas : ExternalGas} {cd : Bytes} {s t u : EvmState}
  {V : VEnv (Dialect c gas)} {funs : FunEnv (Dialect c gas)}
  {σ τ : Vars} {mem : Ram} {x : String} {a : Atom}

variable {f : Expr → Option Val} {fuel : Nat} {e : Expr} {w : U256}

theorem args_sound (good : ExprSound cd funs V σ f)
    {es : List Expr} {vs : List Val} (env : Env cd s) (h : args f es = some vs) :
    ∃ t, EvalArgs (Dialect c gas) funs (bindings cd V σ) s es
      (.vals (vs.map (Val.value cd s.memory)) t) ∧ Same s t s.memory := by
  induction es generalizing vs with
  | nil =>
    cases h
    exact ⟨_,Step.argsNil,.refl _⟩
  | cons e es ih =>
    rw [args] at h
    obtain ⟨ws,hws,hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp hr
    cases he
    obtain ⟨t,ht,st⟩ := ih hws
    obtain ⟨u,hu,tu⟩ := good (env.next st) hv
    rw [st.memory] at hu tu
    exact ⟨u,Step.argsCons ht hu,st.trans tu⟩

theorem eval_sound (fuel : Nat) : ExprSound cd funs V σ (eval σ fuel) := by
  induction fuel with
  | zero => intro e v s env h; contradiction
  | succ n ih =>
    intro e v s env h
    cases e with
    | lit l =>
      cases h
      exact ⟨s,Step.lit,.refl _⟩
    | var x =>
      obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨s,Step.var (get_sound ha),.refl _⟩
    | builtin op es =>
      rw [eval] at h
      obtain ⟨vs,hvs,hop⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨t,ht,st⟩ := args_sound ih env hvs
      obtain ⟨u,hb,tu⟩ := operation_sound (c := c) (gas := gas) (env.next st) hop
      rw [st.memory] at hb tu
      exact ⟨u,Step.builtinOk ht hb,st.trans tu⟩
    | call _ _ => contradiction

def test (σ : Vars) (fuel : Nat) (e : Expr) : Option U256 := do
  let v ← eval σ fuel e
  v.literal

theorem test_sound (env : Env cd s) (h : test σ fuel e = some w) :
    ∃ t, EvalExpr (Dialect c gas) funs (bindings cd V σ) s e (.vals [w] t) ∧
      Same s t s.memory := by
  obtain ⟨v,hv,hw⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,he,st⟩ := eval_sound (funs := funs) (V := V) fuel env hv
  rw [Val.literal_sound hw] at he
  exact ⟨t,he,st⟩

#assert_axioms args_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms eval_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms test_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
