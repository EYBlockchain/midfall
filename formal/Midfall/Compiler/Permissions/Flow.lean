import Midfall.Compiler.Permissions.Heap

/-! Joining abstract states and tracking returns separately from halts. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Permissions

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul.Word (loadWord_congr loadWord_copyInto loadWord_storeWord_same)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM


abbrev Vars := List (Ident × Value)
abbrev Values := List Value

/-- A continuation after normal execution and a possible `leave` from
the nearest function. Halts have no outgoing edge. Refusal is separate
from any of these cases. -/
structure Flow (α : Type) where
  more : Option (α × Heap)
  returns : Option Heap
  deriving Repr

abbrev Result (α : Type) := Option (Flow α)

variable {α β : Type}

def done (x : α) (h : Heap) : Result α := some ⟨some (x,h),none⟩
def stopped : Result α := some ⟨none,none⟩
def exitFun (h : Heap) : Result α := some ⟨none,some h⟩

def joinReturns : Option Heap → Option Heap → Option Heap
  | some a,some b => some (meet a b)
  | none,b => b
  | a,none => a

def next (x : Result α) (f : α → Heap → Result β) : Option (Flow β) := do
  let r ← x
  match r.more with
  | none => return ⟨none,r.returns⟩
  | some (v,h) =>
    let y ← f v h
    return ⟨y.more,joinReturns r.returns y.returns⟩

def joinVars : Vars → Vars → Option Vars
  | [],[] => some []
  | (x,v)::xs,(y,w)::ys => do
    guard (x = y)
    return (x,if v = w then v else .unknown) :: (← joinVars xs ys)
  | _,_ => none

def merge : Option (Vars × Heap) → Option (Vars × Heap) → Option (Option (Vars × Heap))
  | some (xs,a),some (ys,b) => do
      return some (← joinVars xs ys,meet a b)
  | none,x => some x
  | x,none => some x

def join (x y : Result Vars) : Option (Flow Vars) := do
  let s ← x
  let t ← y
  return ⟨← merge s.more t.more,joinReturns s.returns t.returns⟩

def get (xs : Vars) (x : Ident) := (xs.find? fun p => p.1 = x).map Prod.snd

def set : Vars → Ident → Value → Vars
  | [],_,_ => []
  | (y,w)::rest,x,v =>
    if y = x then (x,v)::rest else (y,w)::set rest x v

def setMany (xs : Vars) (names : List Ident) (vs : Values) :=
  (names.zip vs).foldl (fun acc p => set acc p.1 p.2) xs

def zeros (xs : List Ident) : Vars := xs.map fun x => (x,.number 0)
def restore (outer inner : Vars) := inner.drop (inner.length - outer.length)

def recover (rs : List Ident) (out : Flow Vars) : Flow Values :=
  let unknown := List.replicate rs.length Value.unknown
  let possible := match out.more,out.returns with
    | some (vs,h),none => some (rs.map (fun x => (get vs x).getD (.number 0)),h)
    | some (_,h),some b => some (unknown,meet h b)
    | none,some h => some (unknown,h)
    | none,none => none
  ⟨possible,none⟩

/-- Tells the checker which paths to analyze. -/
def test : Value → Option Bool
  | .number x => some (decide (x ≠ 0))
  | _ => none

def onTrue (v : Value) (xs : Vars) (h : Heap) (body : Unit → Result Vars) : Result Vars :=
  match test v with
  | some true => body ()
  | some false => done xs h
  | none => join (done xs h) (body ())




end Midfall.CheckedGenerator.Permissions
