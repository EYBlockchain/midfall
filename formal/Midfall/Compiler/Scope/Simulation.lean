import Midfall.Compiler.Scope.Results

/-!
Simulate every derivation, including argument halts, user calls
with lexical environment restoration, loop exits and early reverts.
Symmetry provides reflection without determinism, termination, gas
or call-success assumptions.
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

variable {L R : Interpretation} {c : ExternalCalls} {gas : ExternalGas}
  {cs : Table} {γ : Ctx} {k : Nat} {e t : E} {s u : S} {a b : Body}

variable {fs : FScope (machine L c gas)} {gs : FScope (machine R c gas)}
  {f : FunEnv (machine L c gas)} {g : FunEnv (machine R c gas)}

variable {x y : Code Op} {z : Res (machine L c gas)} {V : VEnv (machine L c gas)}
  {st : EvmState}

set_option maxHeartbeats 3000000 in
theorem Similar.step (hs : Similar L R x y) (hf : LinkedEnv L R c gas f g)
    (he : Step (machine L c gas) f V st x z) :
    Step (machine R c gas) g V st y (moved R z) := by
  induction he generalizing g y with
  | lit =>
    cases hs with
    | literal _ _ hv =>
      simp only [moved,machine] at *
      rw [hv]
      exact Step.lit
  | var hx =>
    cases hs
    exact Step.var hx
  | builtinOk _ ho ih =>
    cases hs with
    | builtin ha => exact Step.builtinOk (ih ha hf) ho
  | builtinHalt _ ho ih =>
    cases hs with
    | builtin ha => exact Step.builtinHalt (ih ha hf) ho
  | builtinArgsHalt _ ih =>
    cases hs with
    | builtin ha => exact Step.builtinArgsHalt (ih ha hf)
  | callOk _ hl hn _ ho ih ib =>
    cases hs with
    | call ha =>
      obtain ⟨_,_,hfound,hbody,henv⟩ := hf.lookup hl
      have call := ib (.block hbody) henv
      rw [zeros_eq L R] at call
      rw [moved,return_eq L R]
      exact Step.callOk (ih ha hf) hfound hn call ho
  | callHalt _ hl hn _ ih ib =>
    cases hs with
    | call ha =>
      obtain ⟨_,_,hfound,hbody,henv⟩ := hf.lookup hl
      have call := ib (.block hbody) henv
      rw [zeros_eq L R] at call
      exact Step.callHalt (ih ha hf) hfound hn call
  | callArgsHalt _ ih =>
    cases hs with
    | call ha => exact Step.callArgsHalt (ih ha hf)
  | argsNil =>
    cases hs
    exact Step.argsNil
  | argsCons _ _ it ih =>
    cases hs with
    | more hh ht => exact Step.argsCons (it ht hf) (ih hh hf)
  | argsRestHalt _ it =>
    cases hs with
    | more _ ht => exact Step.argsRestHalt (it ht hf)
  | argsHeadHalt _ _ it ih =>
    cases hs with
    | more hh ht => exact Step.argsHeadHalt (it ht hf) (ih hh hf)
  | funDef =>
    cases hs
    exact Step.funDef
  | block _ ih =>
    cases hs with
    | block hb => exact Step.block (ih hb (.cons (hb.linked c gas) hf))
  | letZero =>
    cases hs
    rw [moved,zeros_eq L R]
    exact Step.letZero
  | letVal _ hn ih =>
    cases hs with
    | init hr => exact Step.letVal (ih hr hf) hn
  | letHalt _ ih =>
    cases hs with
    | init hr => exact Step.letHalt (ih hr hf)
  | assignVal _ hn ih =>
    cases hs with
    | assign hr =>
      rw [moved,writes_eq L R]
      exact Step.assignVal (ih hr hf) hn
  | assignHalt _ ih =>
    cases hs with
    | assign hr => exact Step.assignHalt (ih hr hf)
  | exprStmt _ ih =>
    cases hs with
    | effect hr => exact Step.exprStmt (ih hr hf)
  | exprStmtHalt _ ih =>
    cases hs with
    | effect hr => exact Step.exprStmtHalt (ih hr hf)
  | ifTrue _ hn _ ih ib =>
    cases hs with
    | cond hr hb => exact Step.ifTrue (ih hr hf) (test_true hn) (ib (.block hb) hf)
  | ifFalse _ hn ih =>
    cases hs with
    | cond hr _ => exact Step.ifFalse (ih hr hf) (test_false hn)
  | ifHalt _ ih =>
    cases hs with
    | cond hr _ => exact Step.ifHalt (ih hr hf)
  | switchExec _ _ ih ib =>
    cases hs with
    | «switch» hr hcases =>
      refine Step.switchExec (ih hr hf) (ib (.block ?_) hf)
      rw [Interpretation.select_eq,Interpretation.select_eq]
      exact hcases _
  | switchHalt _ ih =>
    cases hs with
    | «switch» hr _ => exact Step.switchHalt (ih hr hf)
  | forLoop _ _ ih ib =>
    cases hs with
    | loopStart hi hl =>
      have h' := LinkedEnv.cons (hi.linked c gas) hf
      exact Step.forLoop (ih hi h') (ib hl h')
  | forInitHalt _ ih =>
    cases hs with
    | loopStart hi _ => exact Step.forInitHalt (ih hi (.cons (hi.linked c gas) hf))
  | «break» => cases hs; exact Step.break
  | «continue» => cases hs; exact Step.continue
  | «leave» => cases hs; exact Step.leave
  | seqNil => cases hs; exact Step.seqNil
  | seqCons _ _ ih it =>
    cases hs with
    | cons hh ht => exact Step.seqCons (ih hh hf) (it ht hf)
  | seqStop _ hn ih =>
    cases hs with
    | cons hh _ => exact Step.seqStop (ih hh hf) hn
  | loopDone _ hn ih =>
    cases hs with
    | loop hr _ _ => exact Step.loopDone (ih hr hf) (test_false hn)
  | loopCondHalt _ ih =>
    cases hs with
    | loop hr _ _ => exact Step.loopCondHalt (ih hr hf)
  | loopStep _ hn _ ho _ _ ih ib ip it =>
    have hnext := it hs hf
    cases hs with
    | loop hr hp hb =>
      exact Step.loopStep (ih hr hf) (test_true hn) (ib (.block hb) hf) ho
        (ip (.block hp) hf) hnext
  | loopPostHalt _ hn _ ho _ ih ib ip =>
    cases hs with
    | loop hr hp hb =>
      exact Step.loopPostHalt (ih hr hf) (test_true hn) (ib (.block hb) hf) ho
        (ip (.block hp) hf)
  | loopBreak _ hn _ ih ib =>
    cases hs with
    | loop hr _ hb => exact Step.loopBreak (ih hr hf) (test_true hn) (ib (.block hb) hf)
  | loopLeave _ hn _ ih ib =>
    cases hs with
    | loop hr _ hb => exact Step.loopLeave (ih hr hf) (test_true hn) (ib (.block hb) hf)
  | loopBodyHalt _ hn _ ih ib =>
    cases hs with
    | loop hr _ hb => exact Step.loopBodyHalt (ih hr hf) (test_true hn) (ib (.block hb) hf)

theorem Similar.iff (hs : Similar L R x y) (hf : LinkedEnv L R c gas f g) :
    Step (machine L c gas) f V st x z ↔
    Step (machine R c gas) g V st y (moved R z) := by
  refine ⟨hs.step hf,fun h => ?_⟩
  simpa only [moved_back] using hs.symm.step hf.symm h

#assert_axioms Similar.step [propext, Quot.sound] native []
#assert_axioms Similar.iff [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Scope

