import Midfall.Compiler.Permissions.Sound

/-! Expressions, nested function calls, early leave and halting arguments. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Permissions

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul.Word (loadWord_congr loadWord_copyInto loadWord_storeWord_same)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM

variable {key : Option (List UInt8)} {address : U256} {s t : EvmState}
  {heap a b : Heap} {p n : Nat}

variable {xs ys : Vars} {V W : List (Ident × U256)} {vs : Values} {ws : List U256}
  {v : Value} {w : U256} {ns : List Ident} {x : Ident}
variable {α β : Type} {r : Flow Values} {u t' : Flow Vars} {o : Outcome}
variable {c : ExternalCalls} {g : ExternalGas} {lim floor : Nat} {res : BuiltinResult U256 EvmState}
variable {prev : Engine} {fs : Funs} {e : Expr Op} {es : List (Expr Op)} {st : Stmt Op}
  {bdy post init : Block Op} {code : Code Op} {run : EResult (Dialect c g)}

set_option maxHeartbeats 900000 in
theorem expr_sound (h : Sound c g floor key prev) (lt : floor ≤ lim) :
    ExprSound c g floor key fs xs heap (.expr e) (evalExpr key lim prev fs xs heap e) := by
  intro address V s r out hv hs ok ev
  cases ev with
  | lit =>
    cases ok
    exact ⟨.lit,_,_,rfl,.cons rfl .nil,hs⟩
  | var he =>
    obtain ⟨v,hx,fit⟩ := Binds.lookup_value hv he
    rw [evalExpr,hx] at ok
    cases ok
    exact ⟨.var he,_,_,rfl,.cons fit .nil,hs⟩
  | builtinOk args op =>
    rw [evalExpr] at ok
    obtain ⟨ea,vs,m,p,ha,hm,hp,ext⟩ := ExprSound.step h.args hv hs ok args
    obtain ⟨perm,desc⟩ := operate_ok lt ha hm hp op
    exact ⟨.builtinOk ea ⟨perm,op⟩,Active.lift desc ext⟩
  | builtinHalt args op =>
    rw [evalExpr] at ok
    obtain ⟨ea,vs,m,p,ha,hm,hp,ext⟩ := ExprSound.step h.args hv hs ok args
    exact ⟨.builtinHalt ea ⟨(operate_ok lt ha hm hp op).1,op⟩,True.intro⟩
  | builtinArgsHalt args =>
    rw [evalExpr] at ok
    exact ⟨.builtinArgsHalt (ExprSound.halt h.args hv hs ok args),True.intro⟩
  | callOk args lookup len body exit =>
    rw [evalExpr] at ok
    obtain ⟨ea,vs,m,p,ha,hm,hp,ext⟩ := ExprSound.step h.args hv hs ok args
    obtain ⟨d,env,he,rfl,rfl⟩ := resolve lookup
    rw [applyFun,he] at hp
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hp
    have bind := Binds.append (Represents.zip ha d.params) (Binds.zeros address d.rets)
    obtain ⟨eb,cover⟩ := h.stmt bind hm hu body
    refine ⟨.callOk ea (found he) len eb exit,?_⟩
    exact Active.lift (cover.recover d.rets exit) ext
  | callHalt args lookup len body =>
    rw [evalExpr] at ok
    obtain ⟨ea,vs,m,p,ha,hm,hp,ext⟩ := ExprSound.step h.args hv hs ok args
    obtain ⟨d,env,he,rfl,rfl⟩ := resolve lookup
    rw [applyFun,he] at hp
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hp
    have bind := Binds.append (Represents.zip ha d.params) (Binds.zeros address d.rets)
    obtain ⟨eb,_⟩ := h.stmt bind hm hu body
    exact ⟨.callHalt ea (found he) len eb,True.intro⟩
  | callArgsHalt args =>
    rw [evalExpr] at ok
    exact ⟨.callArgsHalt (ExprSound.halt h.args hv hs ok args),True.intro⟩


#assert_axioms expr_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
