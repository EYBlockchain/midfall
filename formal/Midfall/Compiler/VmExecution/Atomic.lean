import Midfall.Compiler.VmExecution.Expressions

/-!
Single-variable declarations and assignments, POP and MSTORE. An MSTORE
must write a canonical word to an aligned, representable 32-byte window.
The full chronological write history is retained across lexical scopes.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm.Execution

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)

abbrev Code := YulSemantics.Code Opcode

def Executes {c : ExternalCalls} {gas : ExternalGas} (m : Memory) (s t : EvmState)
    (funs : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas))
    (σ τ : Machine) (code : Code) : Prop :=
  ∃ t', Step (Dialect c gas) funs (bindings m V σ.vars) t code
    (.sres (bindings m V τ.vars) t' .normal) ∧ Effects m s t' τ.writes

def bindVar (ctx : Context) (σ : Machine) (fuel : Nat) (x : String) :
    Option Expr → Option Machine
  | none => some {σ with vars := (x,.lit 0) :: σ.vars}
  | some e => (evaluate ctx σ fuel e).map fun v => {σ with vars := (x,v) :: σ.vars}

def assignVar (ctx : Context) (σ : Machine) (fuel : Nat) (x : String) (e : Expr) :
    Option Machine := do
  let v ← evaluate ctx σ fuel e
  (update x v σ.vars).map fun xs => {σ with vars := xs}

def effect (σ : Machine) (op : Opcode) : List Value → Option Machine
  | [_] => if op = .pop then some σ else none
  | [x,v] => do
    let a ← x.concrete
    let u ← v.canonical
    if op = .mstore ∧ a.toNat % 32 = 0 ∧ a.toNat + 32 ≤ 2^256 then
      some {σ with writes := (a.toNat,u) :: σ.writes}
    else none
  | _ => none

def discard (ctx : Context) (σ : Machine) (fuel : Nat) : Expr → Option Machine
  | .builtin op args => do
    let vs ← arguments (evaluate ctx σ fuel) args
    effect σ op vs
  | _ => none

variable {c : ExternalCalls} {gas : ExternalGas} {m : Memory} {s t : EvmState}
  {ctx : Context} {σ τ : Machine} {fuel : Nat} {funs : FunEnv (Dialect c gas)}
  {V : VEnv (Dialect c gas)}

theorem bindVar_sound (pre : Preconditions ctx m s funs V) {x : String} {e : Option Expr}
    (h : Effects m s t σ.writes) (hr : bindVar ctx σ fuel x e = some τ) :
    Executes m s t funs V σ τ (.stmt (.letDecl [x] e)) := by
  cases e with
  | none =>
    cases hr
    exact ⟨_, Step.letZero, h⟩
  | some e =>
    rw [bindVar] at hr
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨_, he, h'⟩ := evaluate_sound pre σ fuel h hv
    exact ⟨_, Step.letVal he rfl, h'⟩

theorem assignVar_sound (pre : Preconditions ctx m s funs V) {x : String} {e : Expr}
    (h : Effects m s t σ.writes) (hr : assignVar ctx σ fuel x e = some τ) :
    Executes m s t funs V σ τ (.stmt (.assign [x] e)) := by
  unfold assignVar at hr
  obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨xs,hxs,rfl⟩ := Option.map_eq_some_iff.mp rest
  obtain ⟨t', he, h'⟩ := evaluate_sound pre σ fuel h hv
  have e := Step.assignVal (vars := [x]) he rfl
  rw [update_sound hxs] at e
  exact ⟨t', e, h'⟩

theorem effect_sound {t' : EvmState} {args : List Expr} {vs : List Value} {op : Opcode}
    (ha : EvalArgs (Dialect c gas) funs (bindings m V σ.vars) t args
      (.vals (vs.map (Value.eval m)) t'))
    (h : Effects m s t' σ.writes) (hr : effect σ op vs = some τ) :
    Executes m s t funs V σ τ (.stmt (.exprStmt (.builtin op args))) := by
  unfold effect at hr
  split at hr
  · split at hr
    · subst op
      cases hr
      exact ⟨_, Step.exprStmt (Step.builtinOk ha rfl), h⟩
    · contradiction
  · obtain ⟨a,ha',rest⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨u,hu,done⟩ := Option.bind_eq_some_iff.mp rest
    split at done
    · rename_i ok
      obtain ⟨rfl,aligned⟩ := ok
      cases done
      simp only [List.map_cons, List.map_nil, Value.concrete_eval ha',
        ← Value.canonical_eval hu] at ha
      exact ⟨_, Step.exprStmt (Step.builtinOk ha rfl), h.store a.toNat u aligned⟩
    · contradiction
  · contradiction

theorem discard_sound (pre : Preconditions ctx m s funs V) {e : Expr}
    (h : Effects m s t σ.writes) (hr : discard ctx σ fuel e = some τ) :
    Executes m s t funs V σ τ (.stmt (.exprStmt e)) := by
  unfold discard at hr
  split at hr
  · obtain ⟨_,hvs,he⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨_,ha,h'⟩ := arguments_sound (evaluate_sound pre σ fuel) h hvs
    exact effect_sound ha h' he
  · contradiction

#assert_axioms bindVar_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms assignVar_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms discard_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm.Execution
