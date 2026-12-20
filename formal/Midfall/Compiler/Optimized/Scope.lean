import Midfall.Compiler.VmExecution.Run

/-! Lexical scopes for the quotient-hybrid Direct functions. A validation
run sees the actual hoisted declarations, including shadowing and the
callee's lexical environment. A local expression cannot read a caller
variable through an implicit fallback. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)


abbrev Stack := List Block

def environment (c : ExternalCalls) (gas : ExternalGas) (outer : FunEnv (Dialect c gas)) (scopes : Stack) :
    FunEnv (Dialect c gas) := scopes.map (hoist (Dialect c gas)) ++ outer

def castDecl (c : ExternalCalls) (gas : ExternalGas) (d : FDecl evm) :
    FDecl (Dialect c gas) := ⟨d.params, d.rets, d.body⟩

def scopeFind (b : Block) (fn : String) : Option (FDecl evm) :=
  ((hoist evm b).find? (fun p => p.1 = fn)).map Prod.snd

def find : Stack → String → Option (FDecl evm × Stack)
  | [], _ => none
  | b :: bs, fn =>
    match scopeFind b fn with
    | some d => some (d, b :: bs)
    | none => find bs fn

def localValue (xs : Locals) (x : String) :=
  (xs.find? (fun p => p.1 = x)).map Prod.snd

def initial (d : FDecl evm) (vs : List Value) : Locals :=
  d.params.zip vs ++ d.rets.map (·, .lit 0)

def outputs (d : FDecl evm) (xs : Locals) : List Value :=
  d.rets.map fun x => (localValue xs x).getD (.lit 0)

variable {c : ExternalCalls} {gas : ExternalGas} {m : Memory}
  {V : VEnv (Dialect c gas)} {x : String} {v : Value} {xs : Locals}

theorem scopeFind_cast (c : ExternalCalls) (gas : ExternalGas) (b : Block) (fn : String) :
    ((hoist (Dialect c gas) b).find? (fun p => p.1 = fn)).map Prod.snd =
      (scopeFind b fn).map (castDecl c gas) := by
  unfold scopeFind hoist
  induction b with
  | nil => rfl
  | cons a b ih =>
    cases a <;> try exact ih
    rename_i n ps rs body
    by_cases hn : n = fn
    · subst n
      simp [castDecl]
    · simp only [List.filterMap_cons, List.find?_cons, hn, decide_false]
      exact ih

theorem find_sound {outer : FunEnv (Dialect c gas)} {scopes inner : Stack} {d : FDecl evm} {fn : String}
    (h : find scopes fn = some (d,inner)) :
    lookupFun (environment c gas outer scopes) fn =
      some (castDecl c gas d, environment c gas outer inner) := by
  induction scopes with
  | nil => contradiction
  | cons b bs ih =>
    have hc := scopeFind_cast c gas b fn
    rw [find] at h
    change lookupFun (hoist (Dialect c gas) b :: environment c gas outer bs) fn = _
    rw [lookupFun]
    cases hf : scopeFind b fn <;> rw [hf] at h hc
    · cases hg : (hoist (Dialect c gas) b).find? (fun p => p.1 = fn) with
      | none => exact ih h
      | some p => rw [hg] at hc; contradiction
    · cases h
      cases hg : (hoist (Dialect c gas) b).find? (fun p => p.1 = fn) with
      | none => rw [hg] at hc; contradiction
      | some p =>
        rw [hg] at hc
        exact congrArg (fun d => some (d,environment c gas outer (b :: bs))) (Option.some.inj hc)

theorem localValue_sound (h : localValue xs x = some v) :
    VEnv.get (D := Dialect c gas) (bindings m V xs) x = some (v.eval m) := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    obtain ⟨y,u⟩ := p
    by_cases hy : y = x
    · simp [localValue, hy] at h
      cases h
      simp [bindings, VEnv.get, hy]
    · simp only [localValue, List.find?_cons, hy, decide_false] at h
      simpa [bindings, VEnv.get, hy] using ih h

theorem initial_bindings (m : Memory) (d : FDecl evm) (vs : List Value) :
    bindings m [] (initial d vs) =
      d.params.zip (vs.map (Value.eval m)) ++ YulSemantics.bindZeros (Dialect c gas) d.rets := by
  have hz : ∀ (ps : List String) (vs : List Value),
      (ps.zip vs).map (fun p => (p.1, p.2.eval m)) = ps.zip (vs.map (Value.eval m)) := by
    intro ps
    induction ps with
    | nil => intro; simp
    | cons a ps ih => intro vs; cases vs <;> simp [ih]
  simp only [bindings, initial, List.map_append, List.append_nil, hz, List.map_map]
  rfl

theorem outputs_eval (m : Memory) (d : FDecl evm) (xs : Locals) :
    (outputs d xs).map (Value.eval m) =
      d.rets.map (fun x => (VEnv.get (D := Dialect c gas) (bindings m [] xs) x).getD
        (Dialect c gas).zero) := by
  rw [outputs, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply]
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨y,u⟩ := p
    by_cases hy : y = x <;> simp_all [localValue, VEnv.get, bindings]

#assert_axioms find_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms localValue_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms initial_bindings [propext, Classical.choice, Quot.sound] native []
#assert_axioms outputs_eval [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Optimized

