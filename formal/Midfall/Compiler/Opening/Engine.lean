import Midfall.Compiler.Opening.Calls

/-!
Closed PCS execution checker. Only loop guards with concrete values and
the distinguished successful precompile branch can be taken. Inversion
guards are accumulated in evaluation order. The semantics proved in
`Run` has no fuel bound.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (Value Locals bindings modulus restore get update)
open Midfall.CheckedGenerator.Vm.Execution (Opcode Expr Stmt Block Code arguments)
open Midfall.LoweringV2 (callsOf)
open Midfall.Yul.Bridge (hits honestOf ofOutcome toYulReq)


abbrev Engine := Machine → Code → Option Result

def localOnly (b : Block) : Bool :=
  b.all (fun stmt => match stmt with
    | .funDef _ _ _ _ => false
    | _ => true)

def pop (σ : Machine) (ρ : Result) : Result :=
  ⟨{ρ.state with vars := restore σ.vars ρ.state.vars}, ρ.guards⟩

def block (go : Engine) (σ : Machine) (b : Block) : Option Result :=
  if localOnly b then (go σ (.stmts b)).map (pop σ) else none

def start (go : Engine) (σ : Machine) (init : Block) (e : Expr) (post body : Block) :
    Option Result :=
  if localOnly init then do
    let a ← go σ (.stmts init)
    let b ← go a.state (.loop e post body)
    pure (pop σ (a.thenDo b))
  else none

def iteration (ctx : Context) (go : Engine) (σ : Machine) (fuel : Nat)
    (e : Expr) (post body : Block) : Option Result := do
  let w ← test ctx σ fuel e
  if w = 0 then pure (plain σ)
  else
    let a ← go σ (.stmt (.block body))
    let b ← go a.state (.stmt (.block post))
    let c ← go b.state (.loop e post body)
    pure (a.thenDo (b.thenDo c))

def declare (ctx : Context) (σ : Machine) (fuel : Nat) (x : String) : Expr → Option Result
  | .call "scalar_inv" [e] => inverse ctx σ fuel x e
  | e => (bindLet ctx σ fuel x e).map plain

def one (ctx : Context) (go : Engine) (σ : Machine) (fuel : Nat) : Stmt → Option Result
  | .block b => block go σ b
  | .letDecl [x] (some e) => declare ctx σ fuel x e
  | .assign [x] e => (assign ctx σ fuel x e).map plain
  | .exprStmt (.builtin op args) => (action ctx σ fuel op args).map plain
  | .cond e b => (call σ e b).map plain
  | .forLoop init e post body => start go σ init e post body
  | _ => none

def step (ctx : Context) (go : Engine) (fuel : Nat) (σ : Machine) : Code → Option Result
  | .stmt a => one ctx go σ fuel a
  | .stmts [] => some (plain σ)
  | .stmts (a :: as) => do
    let b ← go σ (.stmt a)
    let c ← go b.state (.stmts as)
    pure (b.thenDo c)
  | .loop e post body => iteration ctx go σ fuel e post body
  | _ => none

def execute (ctx : Context) : Nat → Engine
  | 0 => fun _ _ => none
  | fuel+1 => step ctx (execute ctx fuel) fuel

def run (ctx : Context) (fuel : Nat) (h : Heap) (b : Block) : Option (Heap × List Term) :=
  match execute ctx fuel ⟨[],h⟩ (.stmts b) with
  | some ⟨⟨[],out⟩,gs⟩ => some (out,gs)
  | _ => none

end Midfall.CheckedGenerator.Opening
