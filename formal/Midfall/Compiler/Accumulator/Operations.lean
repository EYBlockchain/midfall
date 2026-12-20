import Midfall.Compiler.Accumulator.Scope

/-! Small-step construction rules for the pure arithmetic used by
the actual accumulator Yul functions. All arguments are evaluated
right to left. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Accumulator

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop lookupFun hoist)
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul (PairingProduct)
open Direct (word number_eval)
open Source (Table Body)

variable {c : ExternalCalls} {gas : ExternalGas}
  {f : FunEnv (Dialect c gas)} {V W : VEnv (Dialect c gas)}
  {s t : EvmState} {l : Vm.Plan} {offset : Nat}

abbrev Value (f : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas))
    (s : EvmState) (e : Expr) (a : U256) : Prop :=
  EvalExpr (Dialect c gas) f V s e (.vals [a] s)

variable {x y : Expr} {a b : U256}

namespace Val

theorem literal (n : Nat) : Value f V s (ylit n) (word n) := number_eval _ _ _ n

theorem localVar (name : String) (v : U256) (h : V.get name = some v) :
    Value f V s (yvar name) v := Step.var h

theorem load (h : Value f V s x a) :
    Value f V s (yop .calldataload [x]) (wordFrom s.env.calldata a.toNat) :=
  Step.builtinOk (Step.argsCons Step.argsNil h) rfl

theorem isZero (h : Value f V s x a) :
    Value f V s (yop .iszero [x]) (b2w (a = 0)) :=
  Step.builtinOk (Step.argsCons Step.argsNil h) rfl

theorem add (hx : Value f V s x a) (hy : Value f V s y b) :
    Value f V s (yop .add [x,y]) (a + b) :=
  Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hy) hx) rfl

theorem mul (hx : Value f V s x a) (hy : Value f V s y b) :
    Value f V s (yop .mul [x,y]) (a * b) :=
  Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hy) hx) rfl

theorem div (hx : Value f V s x a) (hy : Value f V s y b) :
    Value f V s (yop .div [x,y]) (if b = 0 then 0 else a / b) :=
  Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hy) hx) rfl

theorem mod (hx : Value f V s x a) (hy : Value f V s y b) :
    Value f V s (yop .mod [x,y]) (if b = 0 then 0 else a % b) :=
  Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hy) hx) rfl

theorem sub (hx : Value f V s x a) (hy : Value f V s y b) :
    Value f V s (yop .sub [x,y]) (a - b) :=
  Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hy) hx) rfl

theorem and (hx : Value f V s x a) (hy : Value f V s y b) :
    Value f V s (yop .and [x,y]) (a &&& b) :=
  Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hy) hx) rfl

theorem or (hx : Value f V s x a) (hy : Value f V s y b) :
    Value f V s (yop .or [x,y]) (a ||| b) :=
  Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hy) hx) rfl

theorem eq (hx : Value f V s x a) (hy : Value f V s y b) :
    Value f V s (yop .eq [x,y]) (b2w (a = b)) :=
  Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hy) hx) rfl

theorem lt (hx : Value f V s x a) (hy : Value f V s y b) :
    Value f V s (yop .lt [x,y]) (b2w (a.ult b)) :=
  Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hy) hx) rfl

theorem gt (hx : Value f V s x a) (hy : Value f V s y b) :
    Value f V s (yop .gt [x,y]) (b2w (b.ult a)) :=
  Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hy) hx) rfl

theorem shl (hx : Value f V s x a) (hy : Value f V s y b) :
    Value f V s (yop .shl [x,y]) (b <<< a.toNat) :=
  Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hy) hx) rfl

theorem shr (hx : Value f V s x a) (hy : Value f V s y b) :
    Value f V s (yop .shr [x,y]) (b >>> a.toNat) :=
  Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hy) hx) rfl

theorem bind {name : String} {rest : Body} {o : YulSemantics.Outcome}
    (hx : Value f V s x a) (k : ExecStmts (Dialect c gas) f ((name,a)::V) s rest W t o) :
    ExecStmts (Dialect c gas) f V s (ylet name x :: rest) W t o :=
  Step.seqCons (Step.letVal hx rfl) k

theorem assign {name : String} {rest : Body} {o : YulSemantics.Outcome}
    (hx : Value f V s x a) (k : ExecStmts (Dialect c gas) f (V.set name a) s rest W t o) :
    ExecStmts (Dialect c gas) f V s (yset name x :: rest) W t o :=
  Step.seqCons (Step.assignVal hx rfl) k

theorem pop {rest : Body} {o : YulSemantics.Outcome}
    (hx : Value f V s x a) (k : ExecStmts (Dialect c gas) f V s rest W t o) :
    ExecStmts (Dialect c gas) f V s (yexpr (yop .pop [x]) :: rest) W t o :=
  Step.seqCons (Step.exprStmt (Step.builtinOk (Step.argsCons Step.argsNil hx) rfl)) k

end Val

#assert_axioms Val.bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Val.assign [propext, Classical.choice, Quot.sound] native []
#assert_axioms Val.pop [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

