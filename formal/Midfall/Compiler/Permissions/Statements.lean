import Midfall.Compiler.Permissions.Sound

/-! Simulation of all statements, including dispatch, lexical scope and loop entry. -/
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

theorem write_eq (impl : Oracle) (V : RealVars) (x : Ident) (v : U256) :
    VEnv.set (D := machine impl) V x v = VEnv.set (D := evm) V x v := by
  induction V with
  | nil => rfl
  | cons p _ ih =>
    obtain ⟨y,w⟩ := p
    simp only [VEnv.set,ih]

theorem writes_eq (impl : Oracle) (V : RealVars) (ns : List Ident) (ws : List U256) :
    VEnv.setMany (D := machine impl) V ns ws = VEnv.setMany (D := evm) V ns ws := by
  unfold VEnv.setMany
  generalize ns.zip ws = ps
  induction ps generalizing V with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.foldl_cons,write_eq]

theorem switch_eq (impl : Oracle) (v : U256) (cs : List (Literal × Block Op))
    (d : Option (Block Op)) :
    YulSemantics.selectSwitch (machine impl) v cs d = YulSemantics.selectSwitch evm v cs d := by
  unfold YulSemantics.selectSwitch
  cases cs.find? (fun p => decide (v = evm.litValue p.1)) <;> rfl

set_option maxHeartbeats 1600000 in
theorem stmt_sound (h : Sound c g floor key prev) :
    StmtSound c g floor key fs xs heap (.stmt st) (evalStmt prev fs xs heap st) := by
  intro address V s u W t o hv hs ok ev
  cases ev with
  | funDef =>
    cases ok
    exact ⟨.funDef,_,_,rfl,hv,hs⟩
  | block body =>
    rw [evalStmt] at ok
    obtain ⟨_,hx,_⟩ := next_ok ok
    rw [← lift_block (core c g)] at body
    obtain ⟨eb,hb⟩ := h.stmts hv hs hx body
    rw [lift_block] at eb
    exact ⟨.block eb,Covers.trim ok hx hb hv⟩
  | letZero =>
    cases ok
    exact ⟨.letZero,_,_,rfl,Binds.append (Binds.zeros address _) hv,hs⟩
  | letVal expr len =>
    rw [evalStmt] at ok
    obtain ⟨ev,vs,m,p,hv',hm,hp,ext⟩ := ExprSound.step h.expr hv hs ok expr
    cases hp
    exact ⟨.letVal ev len,_,_,ext.1.symm,Binds.append (Represents.zip hv' _) hv,hm⟩
  | letHalt expr =>
    rw [evalStmt] at ok
    exact ⟨.letHalt (ExprSound.halt h.expr hv hs ok expr),True.intro⟩
  | assignVal expr len =>
    rw [evalStmt] at ok
    obtain ⟨ev,vs,m,p,hv',hm,hp,ext⟩ := ExprSound.step h.expr hv hs ok expr
    cases hp
    rw [writes_eq (core c g)]
    constructor
    · rw [← writes_eq (restricted c g floor)]
      exact .assignVal ev len
    · exact ⟨_,_,ext.1.symm,Binds.setMany hv _ hv',hm⟩
  | assignHalt expr =>
    rw [evalStmt] at ok
    exact ⟨.assignHalt (ExprSound.halt h.expr hv hs ok expr),True.intro⟩
  | exprStmt expr =>
    rw [evalStmt] at ok
    obtain ⟨ev,_,_,p,_,hm,hp,ext⟩ := ExprSound.step h.expr hv hs ok expr
    cases hp
    exact ⟨.exprStmt ev,_,_,ext.1.symm,hv,hm⟩
  | exprStmtHalt expr =>
    rw [evalStmt] at ok
    exact ⟨.exprStmtHalt (ExprSound.halt h.expr hv hs ok expr),True.intro⟩
  | ifTrue cond ne body =>
    rw [evalStmt] at ok
    obtain ⟨ec,v,m,p,fit,hm,hp,ext⟩ := ExprSound.one h.expr hv hs ok cond
    obtain ⟨b,hb,transfer⟩ := onTrue_pos hp fit ne
    obtain ⟨eb,cover⟩ := h.stmt hv hm hb body
    exact ⟨.ifTrue ec ne eb,(transfer cover).lift ext⟩
  | ifFalse cond eq =>
    rw [evalStmt] at ok
    obtain ⟨ec,v,m,p,fit,hm,hp,ext⟩ := ExprSound.one h.expr hv hs ok cond
    rw [eq] at fit
    exact ⟨.ifFalse ec eq,(onTrue_neg hp fit hv hm).lift ext⟩
  | ifHalt cond =>
    rw [evalStmt] at ok
    exact ⟨.ifHalt (ExprSound.halt h.expr hv hs ok cond),True.intro⟩
  | switchExec cond body =>
    rw [evalStmt] at ok
    obtain ⟨ec,v,m,p,fit,hm,hp,ext⟩ := ExprSound.one h.expr hv hs ok cond
    cases v with
    | number x =>
      change x = _ at fit
      subst x
      rw [switch_eq (core c g)] at body
      obtain ⟨eb,cover⟩ := h.stmt hv hm hp body
      rw [← switch_eq (restricted c g floor)] at eb
      exact ⟨.switchExec ec eb,cover.lift ext⟩
    | _ => contradiction
  | switchHalt cond =>
    rw [evalStmt] at ok
    exact ⟨.switchHalt (ExprSound.halt h.expr hv hs ok cond),True.intro⟩
  | forLoop initial loop =>
    rw [evalStmt] at ok
    obtain ⟨p,hp,_⟩ := next_ok ok
    rw [← lift_block (core c g)] at initial loop
    obtain ⟨ei,_,_,_,hi,hm,hq,eq⟩ := StmtSound.step h.stmts hv hs hp initial
    obtain ⟨el,cover⟩ := h.loop hi hm hq loop
    rw [lift_block] at ei el
    exact ⟨.forLoop ei el,Covers.trim ok hp (cover.lift eq) hv⟩
  | forInitHalt initial =>
    rw [evalStmt] at ok
    obtain ⟨p,hp,_⟩ := next_ok ok
    rw [← lift_block (core c g)] at initial
    obtain ⟨ei,_⟩ := StmtSound.stops h.stmts hv hs hp initial (by intro eq; cases eq)
    rw [lift_block] at ei
    exact ⟨.forInitHalt ei,True.intro⟩
  | «break» | «continue» => contradiction
  | «leave» =>
    cases ok
    exact ⟨.leave,_,rfl,hs⟩


#assert_axioms writes_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms switch_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms stmt_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
