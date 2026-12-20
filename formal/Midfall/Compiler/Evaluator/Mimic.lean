import Midfall.Compiler.Evaluator.Control

/-! Lift memory independence through the full Yul relation. All deterministic
control choices, functions, multiple return values and loop outcomes are
preserved. In particular, this covers nested helper calls in the core. -/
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

variable {floor p : Nat} {s t u s' t' : EvmState}
  {args ws : List U256} {op : Op} {w : U256}


variable {f : FunEnv (coreEvm floor)} {V : VEnv (coreEvm floor)}
  {code : Code Op} {z : Res (coreEvm floor)}

def stateOf : Res (coreEvm floor) → EvmState
  | .eres (.vals _ s) | .eres (.halt s) | .sres _ s _ => s

def reseat (t : EvmState) : Res (coreEvm floor) → Res (coreEvm floor)
  | .eres (.vals vs _) => .eres (.vals vs t)
  | .eres (.halt _) => .eres (.halt t)
  | .sres V _ o => .sres V t o

set_option maxHeartbeats 1000000 in
theorem mimic (h : Step (coreEvm floor) f V s code z) :
    ∀ {s'}, Above floor s s' →
      ∃ t', Above floor (stateOf z) t' ∧ Step (coreEvm floor) f V s' code (reseat t' z) := by
  induction h with
  | lit => exact fun h => ⟨_,h,.lit⟩
  | var hv => exact fun h => ⟨_,h,.var hv⟩
  | builtinOk _ hb ih =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    obtain ⟨_,hb',b⟩ := repeat_ok hb ha
    exact ⟨_,hb',.builtinOk a b⟩
  | builtinHalt _ hb _ => exact False.elim hb.2
  | builtinArgsHalt _ ih =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    exact ⟨_,ha,.builtinArgsHalt a⟩
  | callOk _ hl hn _ ho ih ib =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    obtain ⟨_,hb,b⟩ := ib ha
    exact ⟨_,hb,.callOk a hl hn b ho⟩
  | callHalt _ hl hn _ ih ib =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    obtain ⟨_,hb,b⟩ := ib ha
    exact ⟨_,hb,.callHalt a hl hn b⟩
  | callArgsHalt _ ih =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    exact ⟨_,ha,.callArgsHalt a⟩
  | argsNil => exact fun h => ⟨_,h,.argsNil⟩
  | argsCons _ _ ih it =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    obtain ⟨_,hb,b⟩ := it ha
    exact ⟨_,hb,.argsCons a b⟩
  | argsRestHalt _ ih =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    exact ⟨_,ha,.argsRestHalt a⟩
  | argsHeadHalt _ _ ih it =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    obtain ⟨_,hb,b⟩ := it ha
    exact ⟨_,hb,.argsHeadHalt a b⟩
  | funDef => exact fun h => ⟨_,h,.funDef⟩
  | block _ ih =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    exact ⟨_,ha,.block a⟩
  | letZero => exact fun h => ⟨_,h,.letZero⟩
  | letVal _ hn ih =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    exact ⟨_,ha,.letVal a hn⟩
  | letHalt _ ih =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    exact ⟨_,ha,.letHalt a⟩
  | assignVal _ hn ih =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    exact ⟨_,ha,.assignVal a hn⟩
  | assignHalt _ ih =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    exact ⟨_,ha,.assignHalt a⟩
  | exprStmt _ ih =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    exact ⟨_,ha,.exprStmt a⟩
  | exprStmtHalt _ ih =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    exact ⟨_,ha,.exprStmtHalt a⟩
  | ifTrue _ hn _ ih ib =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    obtain ⟨_,hb,b⟩ := ib ha
    exact ⟨_,hb,.ifTrue a hn b⟩
  | ifFalse _ hn ih =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    exact ⟨_,ha,.ifFalse a hn⟩
  | ifHalt _ ih =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    exact ⟨_,ha,.ifHalt a⟩
  | switchExec _ _ ih ib =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    obtain ⟨_,hb,b⟩ := ib ha
    exact ⟨_,hb,.switchExec a b⟩
  | switchHalt _ ih =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    exact ⟨_,ha,.switchHalt a⟩
  | forLoop _ _ hi hl =>
    intro x h
    obtain ⟨_,ha,a⟩ := hi h
    obtain ⟨_,hb,b⟩ := hl ha
    exact ⟨_,hb,.forLoop a b⟩
  | forInitHalt _ hi =>
    intro x h
    obtain ⟨_,ha,a⟩ := hi h
    exact ⟨_,ha,.forInitHalt a⟩
  | «break» => exact fun h => ⟨_,h,.break⟩
  | «continue» => exact fun h => ⟨_,h,.continue⟩
  | «leave» => exact fun h => ⟨_,h,.leave⟩
  | seqNil => exact fun h => ⟨_,h,.seqNil⟩
  | seqCons _ _ ih it =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    obtain ⟨_,hb,b⟩ := it ha
    exact ⟨_,hb,.seqCons a b⟩
  | seqStop _ hn ih =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    exact ⟨_,ha,.seqStop a hn⟩
  | loopDone _ hn ih =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    exact ⟨_,ha,.loopDone a hn⟩
  | loopCondHalt _ ih =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    exact ⟨_,ha,.loopCondHalt a⟩
  | loopStep _ hn _ hk _ _ ih ib ip il =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    obtain ⟨_,hb,b⟩ := ib ha
    obtain ⟨_,hc,c⟩ := ip hb
    obtain ⟨_,hd,d⟩ := il hc
    exact ⟨_,hd,.loopStep a hn b hk c d⟩
  | loopPostHalt _ hn _ hk _ ih ib ip =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    obtain ⟨_,hb,b⟩ := ib ha
    obtain ⟨_,hc,c⟩ := ip hb
    exact ⟨_,hc,.loopPostHalt a hn b hk c⟩
  | loopBreak _ hn _ ih ib =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    obtain ⟨_,hb,b⟩ := ib ha
    exact ⟨_,hb,.loopBreak a hn b⟩
  | loopLeave _ hn _ ih ib =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    obtain ⟨_,hb,b⟩ := ib ha
    exact ⟨_,hb,.loopLeave a hn b⟩
  | loopBodyHalt _ hn _ ih ib =>
    intro x h
    obtain ⟨_,ha,a⟩ := ih h
    obtain ⟨_,hb,b⟩ := ib ha
    exact ⟨_,hb,.loopBodyHalt a hn b⟩

#assert_axioms mimic [propext, Quot.sound] native []
end Replay

end Midfall.CheckedGenerator.Evaluator

