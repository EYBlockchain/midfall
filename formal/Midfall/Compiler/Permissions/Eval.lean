import Midfall.Compiler.Permissions.Operations

/-! A fail-closed abstract interpreter for the emitted Yul subset. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Permissions

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul.Word (loadWord_congr loadWord_copyInto loadWord_storeWord_same)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM


abbrev Funs := FunEnv evm

/-- A budget bounds recursion depth, independently of the length of
a concrete evaluation. Exhaustion is a refusal to certify. -/
structure Engine where
  expr : Funs → Vars → Heap → Expr Op → Result Values
  args : Funs → Vars → Heap → List (Expr Op) → Result Values
  stmt : Funs → Vars → Heap → Stmt Op → Result Vars
  stmts : Funs → Vars → Heap → Block Op → Result Vars
  loop : Funs → Vars → Heap → Expr Op → Block Op → Block Op → Result Vars

def blocked : Engine :=
  ⟨fun _ _ _ _ => none, fun _ _ _ _ => none, fun _ _ _ _ => none,
    fun _ _ _ _ => none, fun _ _ _ _ _ _ => none⟩

variable (key : Option (List UInt8)) (lim : Nat) (prev : Engine)
  (fs : Funs) (xs : Vars) (h : Heap)

def applyFun (fn : Ident) (vs : Values) (mem : Heap) : Result Values :=
  match YulSemantics.lookupFun fs fn with
  | none => none
  | some (d,env) =>
    (prev.stmt env (d.params.zip vs ++ zeros d.rets) mem (.block d.body)).map (recover d.rets)

def evalExpr : Expr Op → Result Values
  | .lit l => done [.number (evm.litValue l)] h
  | .var x => match get xs x with
    | some v => done [v] h
    | none => none
  | .builtin op args =>
    next (prev.args fs xs h args) fun vs mem => operate key lim mem op vs
  | .call fn args =>
    next (prev.args fs xs h args) (applyFun prev fs fn)

def evalArgs : List (Expr Op) → Result Values
  | [] => done [] h
  | e :: es =>
    next (prev.args fs xs h es) fun vs mem =>
    next (prev.expr fs xs mem e) fun ws post =>
      match ws with
      | [w] => done (w::vs) post
      | _ => none

def trim (outer : Vars) (r : Result Vars) : Result Vars :=
  next r fun inner m => done (restore outer inner) m

def evalStmt : Stmt Op → Result Vars
  | .funDef _ _ _ _ => done xs h
  | .block b => trim xs (prev.stmts (YulSemantics.hoist evm b :: fs) xs h b)
  | .letDecl ns none => done (zeros ns ++ xs) h
  | .letDecl ns (some e) =>
    next (prev.expr fs xs h e) fun vs m => done (ns.zip vs ++ xs) m
  | .assign ns e =>
    next (prev.expr fs xs h e) fun vs m => done (setMany xs ns vs) m
  | .exprStmt e => next (prev.expr fs xs h e) fun _ m => done xs m
  | .cond c b =>
    next (prev.expr fs xs h c) fun vs m =>
      match vs with
      | [v] => onTrue v xs m fun _ => prev.stmt fs xs m (.block b)
      | _ => none
  | .switch c cs d =>
    next (prev.expr fs xs h c) fun vs m =>
      match vs with
      | [.number v] => prev.stmt fs xs m (.block (YulSemantics.selectSwitch evm v cs d))
      | _ => none
  | .forLoop init c post b =>
    let env := YulSemantics.hoist evm init :: fs
    trim xs (next (prev.stmts env xs h init) fun vs m => prev.loop env vs m c post b)
  | .leave => exitFun h
  | .«continue» | .«break» => none

def evalStmts : Block Op → Result Vars
  | [] => done xs h
  | s :: ss => next (prev.stmt fs xs h s) fun ys m => prev.stmts fs ys m ss

def evalLoop (c : Expr Op) (post b : Block Op) : Result Vars :=
  next (prev.expr fs xs h c) fun vs m =>
    match vs with
    | [.number v] =>
      if v = 0 then done xs m else
      next (prev.stmt fs xs m (.block b)) fun ys n =>
      next (prev.stmt fs ys n (.block post)) fun zs k =>
        prev.loop fs zs k c post b
    | _ => none

def stage : Engine := ⟨evalExpr key lim prev, evalArgs prev, evalStmt prev,
  evalStmts prev, evalLoop prev⟩

def engine (budget : Nat) : Engine := Nat.repeat (stage key lim) budget blocked

def analyze (budget : Nat) (locals : Vars) (body : Block Op) : Bool :=
  ((engine key lim budget).stmts [YulSemantics.hoist evm body] locals [] body).isSome




end Midfall.CheckedGenerator.Permissions
