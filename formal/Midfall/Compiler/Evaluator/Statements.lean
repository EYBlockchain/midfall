import Midfall.Compiler.Evaluator.Expressions

/-! Execution of ordinary statements, branch selection and loop entry. -/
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


theorem effect_ok (h : Sound floor a prev) (hs : a.Fixed s) (hx : Binds 0 xs V)
    (he : effect floor a prev fs xs e = some ys) :
    Executes floor a fs V s (.stmt (.exprStmt e)) ys := by
  unfold effect at he
  split at he
  · obtain ⟨vs,ha,hr⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨_,hb,hv⟩ := Option.bind_eq_some_iff.mp hr
    simp [guard] at hb
    cases hv
    obtain ⟨ws,t,eval,hw,ht,ft⟩ := h.args hs hx ha
    obtain ⟨u,b,hu,fu⟩ := write_ok ht hw hb
    exact ⟨_,_,.exprStmt (.builtinOk eval b),hx,hu,ft.trans fu⟩
  · contradiction

theorem enter_ok (h : Sound floor a prev) (hs : a.Fixed s) (hx : Binds 0 xs V)
    (he : enter prev fs xs b = some ys) :
    Executes floor a fs V s (.stmt (.block b)) ys := by
  obtain ⟨_,hb,rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨W,t,exec,hw,ht,ft⟩ := h.stmts hs hx hb
  rw [Stack,Permissions.lift_block] at exec
  exact ⟨_,_,.block exec,hx.restore hw,ht,ft⟩

theorem loopStart_ok {i : Block Op} (h : Sound floor a prev) (hs : a.Fixed s)
    (hx : Binds 0 xs V) (he : loopStart prev fs xs i e p b = some ys) :
    Executes floor a fs V s (.stmt (.forLoop i e p b)) ys := by
  obtain ⟨_,hi,hr⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨_,hl,rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨W,t,start,hw,ht,ft⟩ := h.stmts hs hx hi
  obtain ⟨Z,u,run,hz,hu,fu⟩ := h.loop ht hw hl
  rw [Stack,Permissions.lift_block] at start run
  exact ⟨_,_,.forLoop start run,hx.restore hz,hu,ft.trans fu⟩

theorem branch_ok (h : Sound floor a prev) (hs : a.Fixed s)
    (hx : Binds 0 xs V) (he : branch prev fs xs e b = some ys) :
    Executes floor a fs V s (.stmt (.cond e b)) ys := by
  obtain ⟨w,hc,hr⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨t,eval,ht,ft⟩ := condition_ok h hs hx hc
  split at hr
  · rename_i hz
    cases hr
    exact ⟨_,_,.ifFalse eval hz,hx,ht,ft⟩
  · rename_i hn
    obtain ⟨Z,u,run,hz,hu,fu⟩ := h.stmt ht hx hr
    exact ⟨_,_,.ifTrue eval hn run,hz,hu,ft.trans fu⟩

theorem select_ok {arms : List (Literal × Block Op)} {fallback : Option (Block Op)}
    (h : Sound floor a prev) (hs : a.Fixed s)
    (hx : Binds 0 xs V) (he : select prev fs xs e arms fallback = some ys) :
    Executes floor a fs V s (.stmt (.switch e arms fallback)) ys := by
  obtain ⟨w,hc,hr⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨t,eval,ht,ft⟩ := condition_ok h hs hx hc
  obtain ⟨Z,u,run,hz,hu,fu⟩ := h.stmt ht hx hr
  have eq : selectSwitch evm w arms fallback = selectSwitch (coreEvm floor) w arms fallback :=
    Lift.switchEq evm.Builtin (coreOps floor) w _ _
  rw [eq] at run
  exact ⟨_,_,.switchExec eval run,hz,hu,ft.trans fu⟩

theorem statement_ok (h : Sound floor a prev) (hs : a.Fixed s)
    (hx : Binds 0 xs V) (he : statement floor a prev fs xs stmt = some ys) :
    Executes floor a fs V s (.stmt stmt) ys := by
  unfold statement at he
  split at he
  · exact enter_ok h hs hx he
  · cases he
    exact ⟨_,_,.funDef,hx,hs,.refl _ _⟩
  · cases he
    exact ⟨_,_,.letZero,(Permissions.Binds.zeros 0 _).append hx,hs,.refl _ _⟩
  · obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨w,t,run,hw,ht,ft⟩ := h.expr hs hx hv
    exact ⟨_,_,.letVal run rfl,.cons ⟨rfl,hw⟩ hx,ht,ft⟩
  · rename_i x e
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨w,t,run,hw,ht,ft⟩ := h.expr hs hx hv
    have hr := hx.set x hw
    have eq : VEnv.set (D := evm) V x w = VEnv.set (D := coreEvm floor) V x w :=
      Lift.set (i := evm.Builtin) (coreOps floor) _ _ _
    rw [eq] at hr
    exact ⟨_,_,.assignVal run rfl,hr,ht,ft⟩
  · exact branch_ok h hs hx he
  · exact select_ok h hs hx he
  · exact loopStart_ok h hs hx he
  · exact effect_ok h hs hx he
  · contradiction

theorem sequence_ok (h : Sound floor a prev) (hs : a.Fixed s)
    (hx : Binds 0 xs V) (he : sequence prev fs xs b = some ys) :
    Executes floor a fs V s (.stmts b) ys := by
  cases b with
  | nil =>
    cases he
    exact ⟨_,_,.seqNil,hx,hs,.refl _ _⟩
  | cons st rest =>
    obtain ⟨_,hi,hr⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨W,t,start,hw,ht,ft⟩ := h.stmt hs hx hi
    obtain ⟨Z,u,run,hz,hu,fu⟩ := h.stmts ht hw hr
    exact ⟨_,_,.seqCons start run,hz,hu,ft.trans fu⟩

theorem iteration_ok (h : Sound floor a prev) (hs : a.Fixed s)
    (hx : Binds 0 xs V) (he : iteration prev fs xs e p b = some ys) :
    Executes floor a fs V s (.loop e p b) ys := by
  obtain ⟨w,hc,hr⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨t,eval,ht,ft⟩ := condition_ok h hs hx hc
  split at hr
  · rename_i hz
    cases hr
    exact ⟨_,_,.loopDone eval hz,hx,ht,ft⟩
  · rename_i hn
    obtain ⟨_,hb,hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨_,hp,hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨U,u,body,hu,su,fu⟩ := h.stmt ht hx hb
    obtain ⟨W,v,post,hw,sv,fv⟩ := h.stmt su hu hp
    obtain ⟨Z,z,rest,hz,sz,fz⟩ := h.loop sv hw hr
    exact ⟨_,_,.loopStep eval hn body (.inl rfl) post rest,hz,sz,
      ft.trans (fu.trans (fv.trans fz))⟩

#assert_axioms effect_ok [propext, Quot.sound] native []
#assert_axioms enter_ok [propext, Quot.sound] native []
#assert_axioms loopStart_ok [propext, Quot.sound] native []
#assert_axioms branch_ok [propext, Quot.sound] native []
#assert_axioms select_ok [propext, Quot.sound] native []
#assert_axioms statement_ok [propext, Quot.sound] native []
#assert_axioms sequence_ok [propext, Quot.sound] native []
#assert_axioms iteration_ok [propext, Quot.sound] native []

end Replay

end Midfall.CheckedGenerator.Evaluator

