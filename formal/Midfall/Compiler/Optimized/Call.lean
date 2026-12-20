import Midfall.Compiler.Optimized.Scope

/-! Execute a user-defined function using exactly its declared formal
parameters, zeroed returns and the stack at its definition. Partial or
recursive calls are accepted only if execution actually terminates. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)


structure Context where
  fields : Cells
  fixed : Constants

abbrev Runner := Stack → Machine → Code → Option Machine

def Sound (c : ExternalCalls) (gas : ExternalGas) (outer : FunEnv (Dialect c gas))
    (m : Memory) (s : EvmState)
    (go : Runner) : Prop :=
  ∀ {V : VEnv (Dialect c gas)} {scopes : Stack} {σ τ : Machine} {t code},
    Effects m s t σ.writes → go scopes σ code = some τ →
    Executes m s t (environment c gas outer scopes) V σ τ code

def invoke (go : Runner) (scopes : Stack) (ws : Cells) (fn : String)
    (vs : List Value) : Option (List Value × Cells) := do
  let (d, inner) ← find scopes fn
  if vs.length = d.params.length then
    let last ← go inner ⟨initial d vs, ws⟩ (.stmt (.block d.body))
    some (outputs d last.vars, last.writes)
  else none

variable {c : ExternalCalls} {gas : ExternalGas} {m : Memory} {s t : EvmState}
  {outer : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)}
  {σ τ : Machine} {scopes : Stack} {go : Runner}
  {ctx : Context} {fuel : Nat}


theorem invoke_sound (good : Sound c gas outer m s go)
    {fn : String} {args : List Expr} {vs rs : List Value} {t₁ : EvmState} {ws : Cells}
    (ha : EvalArgs (Dialect c gas) (environment c gas outer scopes) (bindings m V σ.vars) t args
      (.vals (vs.map (Value.eval m)) t₁))
    (h : Effects m s t₁ σ.writes)
    (hi : invoke go scopes σ.writes fn vs = some (rs,ws)) :
    ∃ u, EvalExpr (Dialect c gas) (environment c gas outer scopes) (bindings m V σ.vars) t
      (.call fn args) (.vals (rs.map (Value.eval m)) u) ∧ Effects m s u ws := by
  unfold invoke at hi
  obtain ⟨⟨d,inner⟩,hd,hi⟩ := Option.bind_eq_some_iff.mp hi
  dsimp only at hi
  split at hi
  · rename_i hlen
    obtain ⟨last,hgo,hout⟩ := Option.bind_eq_some_iff.mp hi
    cases hout
    obtain ⟨u,he,hu⟩ := good (V := []) (σ := ⟨initial d vs,σ.writes⟩) h hgo
    change ExecStmt (Dialect c gas) _ (bindings m [] (initial d vs)) _ _ _ _ _ at he
    rw [initial_bindings (c := c) (gas := gas)] at he
    rw [outputs_eval (c := c) (gas := gas)]
    exact ⟨u, Step.callOk ha (find_sound hd) (by rw [List.length_map]; exact hlen)
      he (.inl rfl), hu⟩
  · contradiction

#assert_axioms invoke_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Optimized

