import Midfall.Compiler.Evaluator.Engine

/-! Progress of expressions on arbitrary frames satisfying the word guard. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Evaluator

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl FScope VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun selectSwitch bindZeros restore)
open YulSemantics.EVM
open Permissions (Permit Oracle machine)

namespace Replay

open Permissions (Value Fits Values Vars Binds Represents)
open Vm.Execution (Arithmetic arithmetic modulus)

open Permissions (Funs liftF)

variable {a : Window} {floor n : Nat} {s t u : EvmState}
  {vs : Values} {ws : List U256} {v : Value} {w : U256} {op : Op}
  {xs ys : Vars} {V W : VEnv (coreEvm floor)} {fs : Funs}
  {e : Expr Op} {es : List (Expr Op)} {stmt : Stmt Op} {b p : Block Op}
  {prev : Engine}


theorem binding {x : Ident} (hx : Binds 0 xs V) (he : Permissions.get xs x = some v) :
    ∃ w, VEnv.get V x = some w ∧ Fits 0 v w := by
  have h := hx.lookup x
  rw [he] at h
  generalize hw : VEnv.get (D := evm) V x = w at h
  cases h with
  | some hr =>
    exact ⟨_,hw,hr⟩

theorem invoke_ok {fn : Ident} {args : List (Expr Op)}
    (h : Sound floor a prev) (hs : a.Fixed t) (hw : Represents 0 vs ws)
    (ha : EvalArgs (coreEvm floor) (Stack floor fs) V s args (.vals ws t))
    (he : invoke prev fs fn vs = some v) :
    ∃ w u, EvalExpr (coreEvm floor) (Stack floor fs) V s (.call fn args) (.vals [w] u) ∧
      Fits 0 v w ∧ a.Fixed u ∧ Frame floor t u := by
  unfold invoke at he
  obtain ⟨⟨d,env⟩,hl,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨_,hn,he⟩ := Option.bind_eq_some_iff.mp he
  simp [guard] at hn
  split at he
  · rename_i x hr
    obtain ⟨ys,hb,hv⟩ := Option.bind_eq_some_iff.mp he
    have hx := (hw.zip d.params).append (Permissions.Binds.zeros 0 d.rets)
    obtain ⟨W,u,exec,hW,hu,frame⟩ := h.stmt hs hx hb
    obtain ⟨w,hw',fit⟩ := binding (floor := floor) hW hv
    have get := Permissions.found (impl := coreOps floor) hl
    have call := Step.callOk ha get (hw.length_eq.symm.trans hn) exec (.inl rfl)
    refine ⟨w,u,?_,fit,hu,frame⟩
    change EvalExpr (coreEvm floor) (Stack floor fs) V s (.call fn args)
      (.vals (d.rets.map fun y => (VEnv.get W y).getD 0) u) at call
    rw [hr,List.map_singleton,hw'] at call
    exact call
  · contradiction

theorem expression_ok (h : Sound floor a prev) (hs : a.Fixed s) (hx : Binds 0 xs V)
    (he : expression floor a prev fs xs e = some v) :
    ∃ w t, EvalExpr (coreEvm floor) (Stack floor fs) V s e (.vals [w] t) ∧
      Fits 0 v w ∧ a.Fixed t ∧ Frame floor s t := by
  cases e with
  | lit l =>
    cases he
    exact ⟨_,_,.lit,rfl,hs,.refl _ _⟩
  | var x =>
    obtain ⟨_,hv,hw⟩ := binding hx he
    exact ⟨_,_,.var hv,hw,hs,.refl _ _⟩
  | builtin op es =>
    obtain ⟨vs,ha,hr⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨ws,t,eval,hw,ht,ft⟩ := h.args hs hx ha
    obtain ⟨w,u,b,fit,hu,fu⟩ := read_ok ht hw hr
    exact ⟨_,_,.builtinOk eval b,fit,hu,ft.trans fu⟩
  | call fn es =>
    obtain ⟨vs,ha,hr⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨ws,t,eval,hw,ht,ft⟩ := h.args hs hx ha
    obtain ⟨w,u,b,fit,hu,fu⟩ := invoke_ok h ht hw eval hr
    exact ⟨_,_,b,fit,hu,ft.trans fu⟩

theorem arguments_ok (h : Sound floor a prev) (hs : a.Fixed s) (hx : Binds 0 xs V)
    (he : arguments prev fs xs es = some vs) :
    ∃ ws t, EvalArgs (coreEvm floor) (Stack floor fs) V s es (.vals ws t) ∧
      Represents 0 vs ws ∧ a.Fixed t ∧ Frame floor s t := by
  cases es with
  | nil =>
    cases he
    exact ⟨_,_,.argsNil,.nil,hs,.refl _ _⟩
  | cons e es =>
    obtain ⟨_,ha,hr⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨_,hb,hv⟩ := Option.bind_eq_some_iff.mp hr
    cases hv
    obtain ⟨ws,t,eval,hw,ht,ft⟩ := h.args hs hx ha
    obtain ⟨w,u,b,fit,hu,fu⟩ := h.expr ht hx hb
    exact ⟨_,_,.argsCons eval b,.cons fit hw,hu,ft.trans fu⟩

theorem condition_ok (h : Sound floor a prev) (hs : a.Fixed s) (hx : Binds 0 xs V)
    (he : condition prev fs xs e = some w) :
    ∃ t, EvalExpr (coreEvm floor) (Stack floor fs) V s e (.vals [w] t) ∧
      a.Fixed t ∧ Frame floor s t := by
  obtain ⟨_,hv,hn⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨_,t,eval,fit,ht,ft⟩ := h.expr hs hx hv
  rw [number_ok fit hn]
  exact ⟨_,eval,ht,ft⟩

#assert_axioms binding [propext, Quot.sound] native []
#assert_axioms invoke_ok [propext, Quot.sound] native []
#assert_axioms expression_ok [propext, Quot.sound] native []
#assert_axioms arguments_ok [propext, Quot.sound] native []
#assert_axioms condition_ok [propext, Quot.sound] native []

end Replay

end Midfall.CheckedGenerator.Evaluator

