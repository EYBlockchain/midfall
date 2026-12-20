import Midfall.Compiler.Scope.Bindings

/-!
Compare the signature table to the concrete vendored instruction
graph. Every local instruction with exactly the stated arity has
an outcome. STATICCALL has one exactly when the external environment
supplies a response to its specific request. All completed outcomes
have the checked stack effect, including halts and failed calls.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

open YulSemantics (Dialect FDecl FScope FunEnv VEnv EResult Code Res Step
  EvalExpr EvalArgs ExecStmt ExecStmts ExecLoop Outcome hoist lookupFun selectSwitch bindZeros restore)
open Midfall.Yul

namespace Builtin

open YulSemantics (BuiltinResult)

abbrev Result := BuiltinResult U256 EvmState

def outputs : Result → Nat
  | .ok vs _ => vs.length
  | .halt _ => 0

def Response (c : ExternalCalls) (gas : ExternalGas) (op : Op) (args : List U256) (st : EvmState) : Prop :=
  match op,args with
  | .gas,[] => ∃ amount, gas.Gas st amount
  | .staticcall,[gas,target,inPtr,inLen,_,_] =>
      ∃ response, c.Call
        { kind := .staticcall, gas, target, value := 0,
          input := readBytes st.memory inPtr.toNat inLen.toNat } st response
  | _,_ => True

variable {c : ExternalCalls} {gas : ExternalGas} {op : Op} {args : List U256}
  {st : EvmState} {r : Result} {n m : Nat}

set_option maxHeartbeats 2000000 in
theorem actual (hs : Scope.builtin op = some (n,m))
    (he : (Bridge.Dialect c gas).Builtin op args st r) :
    args.length = n ∧ outputs r = m ∧ Response c gas op args st := by
  change builtinWithExternal c ExternalCreates.none gas op args st r at he
  cases op <;> simp only [Scope.builtin] at hs <;> try contradiction
  all_goals cases hs
  all_goals
    simp only [builtinWithExternal,stepOp,rd0,rd1,un,bin,ter] at he
    split at he <;> try contradiction
  all_goals
    first
    | (obtain ⟨response,hc,rfl⟩ := he; exact ⟨rfl,rfl,_,hc⟩)
    | (cases he; exact ⟨rfl,rfl,True.intro⟩)

private theorem one (h : args.length = 1) : ∃ a, args = [a] := by
  cases args with
  | nil => contradiction
  | cons a t => exact ⟨a,by rw [List.length_eq_zero_iff.mp (Nat.succ.inj h)]⟩

private theorem two (h : args.length = 2) : ∃ a b, args = [a,b] := by
  cases args with
  | nil => contradiction
  | cons a t =>
    obtain ⟨b,rfl⟩ := one (Nat.succ.inj h)
    exact ⟨a,b,rfl⟩

private theorem three (h : args.length = 3) : ∃ a b d, args = [a,b,d] := by
  cases args with
  | nil => contradiction
  | cons a t =>
    obtain ⟨b,d,rfl⟩ := two (Nat.succ.inj h)
    exact ⟨a,b,d,rfl⟩

private theorem four (h : args.length = 4) : ∃ a b d e, args = [a,b,d,e] := by
  cases args with
  | nil => contradiction
  | cons a t =>
    obtain ⟨b,d,e,rfl⟩ := three (Nat.succ.inj h)
    exact ⟨a,b,d,e,rfl⟩

private theorem six (h : args.length = 6) : ∃ a b d e f g, args = [a,b,d,e,f,g] := by
  cases args with
  | nil => contradiction
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b u =>
      obtain ⟨d,e,f,g,rfl⟩ := four (Nat.succ.inj (Nat.succ.inj h))
      exact ⟨a,b,d,e,f,g,rfl⟩

set_option maxHeartbeats 1800000 in
theorem enabled (gas : ExternalGas) (hs : Scope.builtin op = some (n,m))
    (hn : args.length = n) (hr : Response c gas op args st) :
    ∃ r, (Bridge.Dialect c gas).Builtin op args st r := by
  cases op <;> simp only [Scope.builtin] at hs <;> try contradiction
  all_goals cases hs
  case gas =>
    obtain rfl := List.length_eq_zero_iff.mp hn
    obtain ⟨amount,hg⟩ := hr
    exact ⟨_,amount,hg,rfl⟩
  case staticcall =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := six hn
    obtain ⟨response,hc⟩ := hr
    exact ⟨_,response,hc,rfl⟩
  all_goals
    first
    | obtain rfl := List.length_eq_zero_iff.mp hn
    | obtain ⟨_,rfl⟩ := one hn
    | obtain ⟨_,_,rfl⟩ := two hn
    | obtain ⟨_,_,_,rfl⟩ := three hn
    | obtain ⟨_,_,_,_,rfl⟩ := four hn
  all_goals exact ⟨_,rfl⟩

theorem enabled_iff (gas : ExternalGas) (hs : Scope.builtin op = some (n,m)) :
    (∃ r, (Bridge.Dialect c gas).Builtin op args st r) ↔
    args.length = n ∧ Response c gas op args st := by
  constructor
  · rintro ⟨r,h⟩
    have ht := actual hs h
    exact ⟨ht.1,ht.2.2⟩
  · rintro ⟨hn,hr⟩
    exact enabled gas hs hn hr

#assert_axioms actual [propext, Quot.sound] native []
#assert_axioms enabled [propext, Quot.sound] native []
#assert_axioms enabled_iff [propext, Quot.sound] native []

end Builtin

end Midfall.CheckedGenerator.Scope

