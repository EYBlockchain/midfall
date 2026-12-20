import Midfall.Compiler.Evaluator.Abstract

/-!
Only a normal exit from the entire replay is accepted. Each reached
call resolves against the actual hoister and enters its defining
environment. Conditionals, switches and loop tests must be decided
by the certified instruction bytes and concrete locals. Field
arithmetic can depend on arbitrary input values.
-/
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

abbrev Stack (floor : Nat) := liftF (coreOps floor)

structure Engine where
  expr : Funs → Vars → Expr Op → Option Value
  args : Funs → Vars → List (Expr Op) → Option Values
  stmt : Funs → Vars → Stmt Op → Option Vars
  stmts : Funs → Vars → Block Op → Option Vars
  loop : Funs → Vars → Expr Op → Block Op → Block Op → Option Vars

def blocked : Engine :=
  ⟨fun _ _ _ => none,fun _ _ _ => none,fun _ _ _ => none,
   fun _ _ _ => none,fun _ _ _ _ _ => none⟩

section

variable (floor : Nat) (a : Window) (prev : Engine) (fs : Funs) (xs : Vars)

def invoke (fn : Ident) (vs : Values) : Option Value := do
  let (d,env) ← lookupFun fs fn
  guard (vs.length = d.params.length)
  let [x] := d.rets | none
  let ys ← prev.stmt env (d.params.zip vs ++ Permissions.zeros d.rets) (.block d.body)
  Permissions.get ys x

def expression : Expr Op → Option Value
  | .lit l => some (.number (litValue l))
  | .var x => Permissions.get xs x
  | .call fn es => (prev.args fs xs es).bind (invoke prev fs fn)
  | .builtin op es => (prev.args fs xs es).bind (read floor a op)

def arguments : List (Expr Op) → Option Values
  | [] => some []
  | e::es => do
    let vs ← prev.args fs xs es
    let v ← prev.expr fs xs e
    return v::vs

def condition (e : Expr Op) : Option U256 := (prev.expr fs xs e).bind number

def effect : Expr Op → Option Vars
  | .builtin op es => do
    let vs ← prev.args fs xs es
    guard (write floor a op vs)
    return xs
  | _ => none

def enter (b : Block Op) : Option Vars :=
  (prev.stmts (hoist evm b :: fs) xs b).map (Permissions.restore xs)

def loopStart (i : Block Op) (e : Expr Op) (p b : Block Op) : Option Vars := do
  let env := hoist evm i :: fs
  let mid ← prev.stmts env xs i
  (prev.loop env mid e p b).map (Permissions.restore xs)

def branch (e : Expr Op) (b : Block Op) : Option Vars := do
  let w ← condition prev fs xs e
  if w = 0 then some xs else prev.stmt fs xs (.block b)

def select (e : Expr Op) (arms : List (Literal × Block Op)) (fallback : Option (Block Op)) :
    Option Vars := do
  let w ← condition prev fs xs e
  prev.stmt fs xs (.block (selectSwitch evm w arms fallback))

def statement : Stmt Op → Option Vars
  | .block b => enter prev fs xs b
  | .funDef _ _ _ _ => some xs
  | .letDecl names none => some (Permissions.zeros names ++ xs)
  | .letDecl [x] (some e) => (prev.expr fs xs e).map fun v => (x,v)::xs
  | .assign [x] e => (prev.expr fs xs e).map fun v => Permissions.set xs x v
  | .cond e b => branch prev fs xs e b
  | .switch e arms fallback => select prev fs xs e arms fallback
  | .forLoop i e p b => loopStart prev fs xs i e p b
  | .exprStmt e => effect floor a prev fs xs e
  | _ => none

def sequence : Block Op → Option Vars
  | [] => some xs
  | s::ss => do
    let mid ← prev.stmt fs xs s
    prev.stmts fs mid ss

def iteration (e : Expr Op) (p b : Block Op) : Option Vars := do
  let w ← condition prev fs xs e
  if w = 0 then some xs
  else
    let mid ← prev.stmt fs xs (.block b)
    let next ← prev.stmt fs mid (.block p)
    prev.loop fs next e p b

def step : Engine :=
  ⟨expression floor a prev,arguments prev,statement floor a prev,sequence prev,iteration prev⟩

def execute : Nat → Engine
  | 0 => blocked
  | n+1 => step floor a (execute n)

end

def Executes (floor : Nat) (a : Window) (fs : Funs) (V : VEnv (coreEvm floor))
    (s : EvmState) (code : Code Op) (ys : Vars) : Prop :=
  ∃ W t, Step (coreEvm floor) (Stack floor fs) V s code (.sres W t .normal) ∧
    Binds 0 ys W ∧ a.Fixed t ∧ Frame floor s t

structure Sound (floor : Nat) (a : Window) (eng : Engine) : Prop where
  expr : ∀ {fs xs V s e v}, a.Fixed s → Binds 0 xs V → eng.expr fs xs e = some v →
    ∃ w t, EvalExpr (coreEvm floor) (Stack floor fs) V s e (.vals [w] t) ∧
      Fits 0 v w ∧ a.Fixed t ∧ Frame floor s t
  args : ∀ {fs xs V s es vs}, a.Fixed s → Binds 0 xs V → eng.args fs xs es = some vs →
    ∃ ws t, EvalArgs (coreEvm floor) (Stack floor fs) V s es (.vals ws t) ∧
      Represents 0 vs ws ∧ a.Fixed t ∧ Frame floor s t
  stmt : ∀ {fs xs V s stmt ys}, a.Fixed s → Binds 0 xs V → eng.stmt fs xs stmt = some ys →
    Executes floor a fs V s (.stmt stmt) ys
  stmts : ∀ {fs xs V s body ys}, a.Fixed s → Binds 0 xs V → eng.stmts fs xs body = some ys →
    Executes floor a fs V s (.stmts body) ys
  loop : ∀ {fs xs V s e post body ys}, a.Fixed s → Binds 0 xs V →
    eng.loop fs xs e post body = some ys → Executes floor a fs V s (.loop e post body) ys


end Replay

end Midfall.CheckedGenerator.Evaluator

