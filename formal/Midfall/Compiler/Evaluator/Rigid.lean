import Midfall.Compiler.Evaluator.Dialect

/-! An evaluator executing a closed trace cannot acquire an alternative
behaviour by opening the gas and call interfaces. Agreement is required
only at instructions executed by the left dialect. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Evaluator

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl FScope VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun selectSwitch bindZeros restore)
open YulSemantics.EVM
open Permissions (Permit Oracle machine)


namespace Lift

variable {i j : Oracle} {f : FunEnv (machine i)} {V : VEnv (machine i)}
  {s : EvmState} {code : Code Op} {z : Res (machine i)}

def Agrees (i j : Oracle) : Prop :=
  ∀ {op args s a b}, i op args s a → j op args s b → a = b

set_option maxHeartbeats 1300000 in
theorem agrees_open (c : ExternalCalls) (g : ExternalGas) :
    Agrees evm.Builtin (Dialect c g).Builtin := by
  intro op args s a b h k
  change stepOp op args s = some a at h
  change builtinWithExternal c ExternalCreates.none g op args s b at k
  cases op <;> first | exact Option.some.inj (h.symm.trans k) | simp [stepOp] at h

set_option maxHeartbeats 2500000 in
theorem unique (det : Agrees i j) (run : Step (machine i) f V s code z) :
    ∀ {z'}, Step (machine j) (stack j f) V s code z' → result j z = z' := by
  induction run with
  | lit => intro r h; cases h; rfl
  | var x =>
    intro r h; cases h with
    | var y => cases (x.symm.trans y); rfl
  | builtinOk _ hb ih =>
    intro r h; cases h with
    | builtinOk a b => cases ih a; cases det hb b; rfl
    | builtinHalt a b => cases ih a; cases det hb b
    | builtinArgsHalt a => cases ih a
  | builtinHalt _ hb ih =>
    intro r h; cases h with
    | builtinOk a b => cases ih a; cases det hb b
    | builtinHalt a b => cases ih a; cases det hb b; rfl
    | builtinArgsHalt a => cases ih a
  | builtinArgsHalt _ ih =>
    intro r h; cases h with
    | builtinOk a _ | builtinHalt a _ => cases ih a
    | builtinArgsHalt a => cases ih a; rfl
  | callOk _ find _ _ ok ih ib =>
    intro r h; cases h with
    | callOk a h _ b _ =>
      cases ih a
      rw [finds,find] at h
      cases h
      cases ib b
      rfl
    | callHalt a h _ b =>
      cases ih a
      rw [finds,find] at h
      cases h
      cases ib b
      simp at ok
    | callArgsHalt a => cases ih a
  | callHalt _ find _ _ ih ib =>
    intro r h; cases h with
    | callOk a h _ b ok =>
      cases ih a
      rw [finds,find] at h
      cases h
      cases ib b
      simp at ok
    | callHalt a h _ b =>
      cases ih a
      rw [finds,find] at h
      cases h
      cases ib b
      rfl
    | callArgsHalt a => cases ih a
  | callArgsHalt _ ih =>
    intro r h; cases h with
    | callOk a _ _ _ _ | callHalt a _ _ _ => cases ih a
    | callArgsHalt a => cases ih a; rfl
  | argsNil => intro r h; cases h; rfl
  | argsCons _ _ ih it =>
    intro r h; cases h with
    | argsCons a b => cases ih a; cases it b; rfl
    | argsHeadHalt a b => cases ih a; cases it b
    | argsRestHalt a => cases ih a
  | argsRestHalt _ ih =>
    intro r h; cases h with
    | argsCons a _ | argsHeadHalt a _ => cases ih a
    | argsRestHalt a => cases ih a; rfl
  | argsHeadHalt _ _ ih it =>
    intro r h; cases h with
    | argsCons a b => cases ih a; cases it b
    | argsHeadHalt a b => cases ih a; cases it b; rfl
    | argsRestHalt a => cases ih a
  | funDef => intro r h; cases h; rfl
  | block _ ih =>
    intro r h; cases h with
    | block a => rw [enters] at ih; cases ih a; rfl
  | letZero => intro r h; cases h; rfl
  | letVal _ _ ih =>
    intro r h; cases h with
    | letVal a _ => cases ih a; rfl
    | letHalt a => cases ih a
  | letHalt _ ih =>
    intro r h; cases h with
    | letVal a _ => cases ih a
    | letHalt a => cases ih a; rfl
  | assignVal _ _ ih =>
    intro r h; cases h with
    | assignVal a _ => cases ih a; rw [result,sets j]
    | assignHalt a => cases ih a
  | assignHalt _ ih =>
    intro r h; cases h with
    | assignVal a _ => cases ih a
    | assignHalt a => cases ih a; rfl
  | exprStmt _ ih =>
    intro r h; cases h with
    | exprStmt a => cases ih a; rfl
    | exprStmtHalt a => cases ih a
  | exprStmtHalt _ ih =>
    intro r h; cases h with
    | exprStmt a => cases ih a
    | exprStmtHalt a => cases ih a; rfl
  | ifTrue _ hn _ ih ib =>
    intro r h; cases h with
    | ifTrue a _ b => cases ih a; exact ib b
    | ifFalse a h => cases ih a; exact (hn h).elim
    | ifHalt a => cases ih a
  | ifFalse _ hz ih =>
    intro r h; cases h with
    | ifTrue a hn _ => cases ih a; exact (hn hz).elim
    | ifFalse a _ => cases ih a; rfl
    | ifHalt a => cases ih a
  | ifHalt _ ih =>
    intro r h; cases h with
    | ifTrue a _ _ | ifFalse a _ => cases ih a
    | ifHalt a => cases ih a; rfl
  | switchExec _ _ ih ib =>
    intro r h; cases h with
    | switchExec a b => cases ih a; rw [switchEq i j] at ib; exact ib b
    | switchHalt a => cases ih a
  | switchHalt _ ih =>
    intro r h; cases h with
    | switchExec a _ => cases ih a
    | switchHalt a => cases ih a; rfl
  | forLoop _ _ hi hl =>
    rw [enters] at hi hl
    intro r h; cases h with
    | forLoop a b => cases hi a; cases hl b; rfl
    | forInitHalt a => cases hi a
  | forInitHalt _ hi =>
    rw [enters] at hi
    intro r h; cases h with
    | forLoop a _ => cases hi a
    | forInitHalt a => cases hi a; rfl
  | «break» | «continue» | «leave» | seqNil => intro r h; cases h; rfl
  | seqCons _ _ ih it =>
    intro r h; cases h with
    | seqCons a b => cases ih a; exact it b
    | seqStop a hn => cases ih a; exact (hn rfl).elim
  | seqStop _ hn ih =>
    intro r h; cases h with
    | seqCons a _ => cases ih a; exact (hn rfl).elim
    | seqStop a _ => exact ih a
  | loopDone _ hz ih =>
    intro r h; cases h with
    | loopDone a _ => cases ih a; rfl
    | loopCondHalt a => cases ih a
    | loopStep a hn _ _ _ _ | loopPostHalt a hn _ _ _
    | loopBreak a hn _ | loopLeave a hn _ | loopBodyHalt a hn _ =>
      cases ih a; exact (hn hz).elim
  | loopCondHalt _ ih =>
    intro r h; cases h with
    | loopCondHalt a => cases ih a; rfl
    | loopDone a _ | loopStep a _ _ _ _ _ | loopPostHalt a _ _ _ _
    | loopBreak a _ _ | loopLeave a _ _ | loopBodyHalt a _ _ => cases ih a
  | loopStep _ hn _ ok _ _ ih ib ip il =>
    intro r h; cases h with
    | loopDone a hz => cases ih a; exact (hn hz).elim
    | loopCondHalt a => cases ih a
    | loopStep a _ b _ p l => cases ih a; cases ib b; cases ip p; exact il l
    | loopPostHalt a _ b _ p => cases ih a; cases ib b; cases ip p
    | loopBreak a _ b | loopLeave a _ b | loopBodyHalt a _ b =>
      cases ih a; cases ib b; simp at ok
  | loopPostHalt _ hn _ ok _ ih ib ip =>
    intro r h; cases h with
    | loopDone a hz => cases ih a; exact (hn hz).elim
    | loopCondHalt a => cases ih a
    | loopStep a _ b _ p _ => cases ih a; cases ib b; cases ip p
    | loopPostHalt a _ b _ p => cases ih a; cases ib b; exact ip p
    | loopBreak a _ b | loopLeave a _ b | loopBodyHalt a _ b =>
      cases ih a; cases ib b; simp at ok
  | loopBreak _ hn _ ih ib =>
    intro r h; cases h with
    | loopDone a hz => cases ih a; exact (hn hz).elim
    | loopCondHalt a => cases ih a
    | loopStep a _ b ok _ _ | loopPostHalt a _ b ok _ =>
      cases ih a; cases ib b; simp at ok
    | loopBreak a _ b => cases ih a; cases ib b; rfl
    | loopLeave a _ b | loopBodyHalt a _ b => cases ih a; cases ib b
  | loopLeave _ hn _ ih ib =>
    intro r h; cases h with
    | loopDone a hz => cases ih a; exact (hn hz).elim
    | loopCondHalt a => cases ih a
    | loopStep a _ b ok _ _ | loopPostHalt a _ b ok _ =>
      cases ih a; cases ib b; simp at ok
    | loopLeave a _ b => cases ih a; exact ib b
    | loopBreak a _ b | loopBodyHalt a _ b => cases ih a; cases ib b
  | loopBodyHalt _ hn _ ih ib =>
    intro r h; cases h with
    | loopDone a hz => cases ih a; exact (hn hz).elim
    | loopCondHalt a => cases ih a
    | loopStep a _ b ok _ _ | loopPostHalt a _ b ok _ =>
      cases ih a; cases ib b; simp at ok
    | loopBodyHalt a _ b => cases ih a; exact ib b
    | loopLeave a _ b | loopBreak a _ b => cases ih a; cases ib b

#assert_axioms agrees_open [propext, Quot.sound] native []
#assert_axioms unique [propext, Quot.sound] native []
theorem same {c : ExternalCalls} {g : ExternalGas} {b : Block Op}
    {V W X : List (Ident × U256)} {t u : EvmState} {o r : Outcome}
    (h : ExecStmts evm [hoist evm b] V s b W t o)
    (k : ExecStmts (Dialect c g) [hoist (Dialect c g) b] V s b X u r) :
    W = X ∧ t = u ∧ o = r := by
  have eq := unique (i := evm.Builtin) (j := (Dialect c g).Builtin) (z' := .sres X u r) (agrees_open c g) h
  rw [enters] at eq
  exact Res.sres.inj (eq k)

#assert_axioms same [propext, Quot.sound] native []
end Lift

end Midfall.CheckedGenerator.Evaluator

