import Midfall.Compiler.Opening.Atomic

/-!
Executable call-site checks. Only the exact inlined G1ADD and G1MSM call
shapes are accepted. The point carried by a new cell records every staged
input and coefficient, including repeated group elements.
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


def inverse (ctx : Context) (σ : Machine) (n : Nat) (x : String) (e : Expr) : Option Result := do
  let v ← expression ctx σ n e
  let a ← v.canonical
  let b ← ctx.inverses.lookup a
  pure ⟨⟨(x,.field b) :: σ.vars, forget σ.heap ctx.scratch 192⟩,[a]⟩

structure Call where
  gasN : Nat
  address : Nat
  input : Nat
  len : Nat
  output : Nat

def Call.body (d : Call) : Block :=
  [.assign ["success"] (.builtin .staticcall [
    .lit (.number d.gasN),.lit (.number d.address),.lit (.number d.input),
    .lit (.number d.len),.lit (.number d.output),.lit (.number 128)]),
   .assign ["success"] (.builtin .and [.var "success",
    .builtin .eq [.builtin .returndatasize [],.lit (.number 128)]])]

def readCall : Expr → Block → Option Call
  | .var "success",
      [.assign ["success"] (.builtin .staticcall [
        .lit (.number g),.lit (.number a),.lit (.number i),
        .lit (.number n),.lit (.number o),.lit (.number 128)]),
       .assign ["success"] (.builtin .and [.var "success",
        .builtin .eq [.builtin .returndatasize [],.lit (.number 128)]])] =>
    some ⟨g,a,i,n,o⟩
  | _,_ => none

theorem readCall_sound {e : Expr} {b : Block} {d : Call} (h : readCall e b = some d) :
    e = .var "success" ∧ b = d.body := by
  unfold readCall at h
  split at h
  · cases h
    exact ⟨rfl,rfl⟩
  · contradiction

def msmPoints (h : Heap) : Nat → Nat → Option Point
  | 0,_ => some []
  | k+1,p => do
    let qs ← pointAt h p
    let w ← load h (p+128)
    let a ← w.canonical
    let tail ← msmPoints h k (p+160)
    pure (scaled a qs ++ tail)

def callPoints (h : Heap) (d : Call) : Option Point :=
  if d.address = 11 ∧ d.len = 256 then do
    let qs ← pointAt h d.input
    let rs ← pointAt h (d.input+128)
    pure (qs ++ rs)
  else if d.address = 12 ∧ d.len > 0 ∧ d.len % 160 = 0 then
    msmPoints h (d.len / 160) d.input
  else none

def call (σ : Machine) (e : Expr) (b : Block) : Option Machine := do
  let d ← readCall e b
  if get "success" σ.vars = none ∧ d.input < 2^256 ∧ d.len < 2^256 ∧ d.output < 2^256 then
    let qs ← callPoints σ.heap d
    pure {σ with heap := insert σ.heap d.output (.point qs)}
  else none

#assert_axioms readCall_sound [propext] native []

end Midfall.CheckedGenerator.Opening
