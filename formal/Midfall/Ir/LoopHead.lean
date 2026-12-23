import YulSemantics.Ast
import YulSemantics.Dialect.EVM

/-!
# Midfall.Ir.LoopHead: no loop of a Yul block is left from its init or post block

## Purpose
A Yul loop is `for { init } c { post } { body }`. The vendored semantics
(`YulSemantics.BigStep`) has two rules for how `init` may end: normally (`forLoop`) and by halting
the call (`forInitHalt`); and two for `post`: normally (`loopStep`) and by halting (`loopPostHalt`).
A run in which one of them ends with `leave`, `break` or `continue` has no rule. It is *stuck*: the
semantics gives the whole program no result. Yul itself forbids `break` and `continue` there, and
solc refuses them; but it allows `leave` there inside a function, and solc compiles it.

This file has the test that a block has no such loop. The generator runs it on every loop it prints
(`Midfall.Gen.cstOk`). `Midfall.Proofs.Yul.LoopHead` proves that the test is enough, and
`Midfall.Proofs.Text.gen_loopHeads` that every generated contract passes it. Layer: the code type
(SPEC §3), its link to the vendored semantics.

## Main definitions
* `noJump`, `noJumpL`: a statement, a list, contains no `leave`, `break` or `continue` that is not
  inside the definition of a function.
* `headsOk`, `headsOkL`: in every loop of a statement, of a list, at any depth, `init` and `post`
  satisfy `noJumpL`.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
`noJump` refuses a little more than what is stuck: a `break` in the body of a loop that is itself in
an `init` block ends that inner loop only, and is refused all the same. No generated loop has a
loop in its `init` or `post` block, so the simpler test costs nothing.

A `break` or `continue` outside every loop is stuck too, and is not looked for: solc refuses it,
and the generator's code type (`Midfall.Ir.ACode`) has neither statement.

## References
`vendor/yul-semantics/YulSemantics/BigStep.lean`, the rules named above; the Yul specification,
"Restrictions on the Grammar"; SPEC §2.6 (what is trusted of the semantics).
-/
set_option autoImplicit false

namespace Midfall.Ir
open YulSemantics YulSemantics.EVM

mutual
/-- **The statement has no `leave`, `break` or `continue`** outside the definitions of functions
    that it contains. (A `leave` in a function defined here ends that function, not the statement;
    a definition that is executed does nothing.) Every run of such a statement ends normally or
    halts the call (`Midfall.Proofs.Yul.noJump_outcome`). -/
def noJump : Stmt EVM.Op → Bool
  | .leave | .break | .continue => false
  | .block b | .cond _ b => noJumpL b
  | .switch _ cs d => noJumpCases cs && noJumpDefault d
  | .forLoop i _ p b => noJumpL i && noJumpL p && noJumpL b
  | .funDef .. | .letDecl .. | .assign .. | .exprStmt _ => true
/-- `noJump` of every statement of a list. -/
def noJumpL : List (Stmt EVM.Op) → Bool
  | [] => true
  | s :: ss => noJump s && noJumpL ss
/-- `noJumpL` of every case of a `switch`. -/
def noJumpCases : List (Literal × List (Stmt EVM.Op)) → Bool
  | [] => true
  | (_, b) :: cs => noJumpL b && noJumpCases cs
/-- `noJumpL` of the default of a `switch`, if there is one. -/
def noJumpDefault : Option (List (Stmt EVM.Op)) → Bool
  | none => true
  | some b => noJumpL b
end

mutual
/-- **No loop of the statement can be left from its init or post block**: in every `for` that the
    statement contains, at any depth and in the functions it defines too, these two blocks satisfy
    `noJumpL`. -/
def headsOk : Stmt EVM.Op → Bool
  | .forLoop i _ p b => noJumpL i && noJumpL p && headsOkL i && headsOkL p && headsOkL b
  | .block b | .cond _ b | .funDef _ _ _ b => headsOkL b
  | .switch _ cs d => headsOkCases cs && headsOkDefault d
  | .letDecl .. | .assign .. | .exprStmt _ | .leave | .break | .continue => true
/-- `headsOk` of every statement of a list. -/
def headsOkL : List (Stmt EVM.Op) → Bool
  | [] => true
  | s :: ss => headsOk s && headsOkL ss
/-- `headsOkL` of every case of a `switch`. -/
def headsOkCases : List (Literal × List (Stmt EVM.Op)) → Bool
  | [] => true
  | (_, b) :: cs => headsOkL b && headsOkCases cs
/-- `headsOkL` of the default of a `switch`, if there is one. -/
def headsOkDefault : Option (List (Stmt EVM.Op)) → Bool
  | none => true
  | some b => headsOkL b
end

end Midfall.Ir
