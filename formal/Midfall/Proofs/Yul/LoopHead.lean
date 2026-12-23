import Midfall.Ir.LoopHead
import Midfall.Proofs.Yul.Run

/-!
# Midfall.Proofs.Yul.LoopHead: what the test of the loops' init and post blocks is worth

## Purpose
The vendored semantics has no rule for a loop whose init or post block ends with `leave`, `break` or
`continue` (`Midfall.Ir.LoopHead`). This file proves that a block which passes the test `headsOk`
never needs one: its init and post blocks end normally or halt, and for both endings there is a
rule. Layer: the Yul layer of the lowering proofs (SPEC §4).

## Main definitions
* `CalmCode`: `noJump` for the code classes of the run judgement.

## Main statements
* `leave_init_stuck`: the gap: a loop whose init block is `leave` has no run.
* `noJump_outcome`: a run of statements without `leave`, `break`, `continue` ends normally or halts.
* `loopHead_outcome`: **so do the init block and the post block of every loop that passes
  `headsOk`**, in every world.

## Proof strategy
Induction on the run. An outcome other than normal and halt starts at one of the three statements
and is passed on by lists, blocks, `if`, `switch` and loops; a call of a function passes on none.

## Assumptions
None.

## References
`vendor/yul-semantics/YulSemantics/BigStep.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Yul
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir

/-- **The gap, on the smallest case**: `for { leave } c { post } { body }` has no run at all, in any
    world, from any state. solc compiles it, inside a function, to code that returns from the
    function. The test refuses it (the example below). -/
theorem leave_init_stuck {c : ExternalCalls} {g : ExternalGas} (cond : Expr EVM.Op)
    (post body : Block EVM.Op) (funs : FunEnv (DG c g)) (V : VEnv (DG c g)) (st : EvmState)
    (V' : VEnv (DG c g)) (st' : EvmState) (o : Outcome) :
    ¬ ExecStmt (DG c g) funs V st (.forLoop [.leave] cond post body) V' st' o := by
  intro h
  -- Both rules for a loop run the init block first, to a normal end or to a halt.
  cases h with
  | forLoop h _ => cases h with
    | seqCons h _ => cases h
    | seqStop _ hn => exact hn rfl
  | forInitHalt h => cases h with
    | seqCons h _ => cases h
    | seqStop h _ => cases h

/-- The test refuses a `leave` in an init block and, inside an `if`, in a post block, of a loop in a
    function; and accepts one in the body of a loop. -/
example :
    headsOk (.funDef "f" [] [] [.forLoop [.leave] (.var "x") [] []]) = false ∧
    headsOk (.funDef "f" [] [] [.forLoop [] (.var "x") [.cond (.var "x") [.leave]] []]) = false ∧
    headsOk (.funDef "f" [] [] [.forLoop [] (.var "x") [] [.leave]]) = true :=
  ⟨rfl, rfl, rfl⟩

/-- `noJump` for a piece of code that the judgement `Step` runs: a statement, a list, the iterations
    of a loop. Nothing is asked of an expression, which has no outcome. -/
def CalmCode : YulSemantics.Code EVM.Op → Prop
  | .expr _ | .args _ => True
  | .stmt s => noJump s = true
  | .stmts ss => noJumpL ss = true
  | .loop _ post body => noJumpL post = true ∧ noJumpL body = true

/-- The block that a `switch` runs has no jump if its cases and its default have none. Used by
    `noJump_outcome`. -/
theorem noJump_selectSwitch {c : ExternalCalls} {g : ExternalGas} (v : U256)
    {cs : List (Literal × List (Stmt EVM.Op))} {d : Option (List (Stmt EVM.Op))}
    (hc : noJumpCases cs = true) (hd : noJumpDefault d = true) :
    noJumpL (selectSwitch (DG c g) v cs d) = true := by
  -- Induction on the cases: the first one is taken, or the search goes on.
  induction cs with
  | nil => cases d with
    | none => rfl
    | some b => exact hd
  | cons p cs ih =>
      simp only [noJumpCases, Bool.and_eq_true] at hc
      have ih := ih hc.2
      simp only [selectSwitch, List.find?_cons] at ih ⊢
      by_cases hv : v = (DG c g).litValue p.1
      · simpa only [hv, decide_true] using hc.1
      · simpa only [hv, decide_false] using ih

/-- **Statements without `leave`, `break` and `continue` end normally or halt the call.** Reading
    guide:
    * Statement: let `code` be a statement, a list of statements or the iterations of a loop that
      satisfies `noJump`. In every world (any answers of calls and of `gas()`), from any state,
      with any functions and variables in scope, a run of `code` ends normally or by halting.
    * Hypothesis: `h`, the test. Nothing is asked of the functions that `code` calls: a `leave`
      in one of them ends that function.
    * It does not say: that a run exists (a run may be stuck for another reason, such as an unbound
      variable, or may not terminate).
    * Used by `loopHead_outcome`. -/
theorem noJump_outcome {c : ExternalCalls} {g : ExternalGas} {funs : FunEnv (DG c g)}
    {V : VEnv (DG c g)} {st : EvmState} {code : YulSemantics.Code EVM.Op}
    {V' : VEnv (DG c g)} {st' : EvmState} {o : Outcome}
    (hr : Step (DG c g) funs V st code (.sres V' st' o)) (h : CalmCode code) :
    o = .normal ∨ o = .halt := by
  -- Induction on the run. Each rule ends normally or halts, or passes on the outcome of a part,
  -- or is one of the three statements, which the test refuses.
  generalize hres : YulSemantics.Res.sres V' st' o = res at hr
  induction hr generalizing V' st' o with
  | «break» | «continue» | «leave» => simp [CalmCode, noJump] at h
  | block _ ih => cases hres; exact ih h rfl
  | ifTrue _ _ _ _ ih => cases hres; exact ih h rfl
  | switchExec _ _ _ ih =>
      cases hres
      simp only [CalmCode, noJump, Bool.and_eq_true] at h
      exact ih (noJump_selectSwitch _ h.1 h.2) rfl
  | forLoop _ _ _ ih =>
      cases hres
      simp only [CalmCode, noJump, Bool.and_eq_true] at h
      exact ih ⟨h.1.2, h.2⟩ rfl
  | seqCons _ _ _ ih =>
      cases hres
      simp only [CalmCode, noJumpL, Bool.and_eq_true] at h
      exact ih h.2 rfl
  | seqStop _ _ ih =>
      cases hres
      simp only [CalmCode, noJumpL, Bool.and_eq_true] at h
      exact ih h.1 rfl
  | loopStep _ _ _ _ _ _ _ _ _ ih => cases hres; exact ih h rfl
  | loopLeave _ _ _ _ ih => exact absurd (ih h.2 rfl) (by simp)
  | _ => cases hres <;> simp

/-- **The two blocks at the head of a loop end normally or halt**, so the semantics has a rule for
    what follows. Reading guide:
    * Statement: let the loop `for { init } c { post } { body }` pass the test `headsOk`. In every
      world and from every state, (a) a run of the statements of `init` ends normally, and then the
      rule `forLoop` goes on with the iterations, or halts, and then `forInitHalt` ends the loop;
      (b) a run of the block `post` ends normally, and then `loopStep` goes on with the next
      iteration, or halts, and then `loopPostHalt` ends the loop.
    * Why it matters: these four are all the rules of the vendored semantics for the two blocks. If
      one of them could end with `leave`, the semantics would have no result where solc's code has
      one, and "no run returns `true`" would be said of a contract that may return `true`.
    * Hypothesis: `h`, the test. `Midfall.Proofs.Text.gen_loopHeads` gives it for every loop of
      every generated contract.
    * It does not say: that `init` or `post` has a run; anything about `body`, for whose five
      outcomes there are rules. -/
theorem loopHead_outcome {c : ExternalCalls} {g : ExternalGas} {init post body : Block EVM.Op}
    {cond : Expr EVM.Op} (h : headsOk (.forLoop init cond post body) = true)
    (funs : FunEnv (DG c g)) (V : VEnv (DG c g)) (st : EvmState) (V' : VEnv (DG c g))
    (st' : EvmState) (o : Outcome) :
    (ExecStmts (DG c g) funs V st init V' st' o → o = .normal ∨ o = .halt) ∧
    (ExecStmt (DG c g) funs V st (.block post) V' st' o → o = .normal ∨ o = .halt) := by
  simp only [headsOk, Bool.and_eq_true] at h
  exact ⟨fun hr => noJump_outcome hr h.1.1.1.1, fun hr => noJump_outcome hr h.1.1.1.2⟩

end Midfall.Proofs.Yul
