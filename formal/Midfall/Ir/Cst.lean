import Midfall.Ir.Deco
import YulSemantics

/-!
# Midfall.Ir.Cst: the decorated Yul tree and its erasure

## Purpose
The one tree the printer prints (SPEC §9, "Text"; PLAN §3 decision 42). `Cst` is plain Yul (no
annotations: no slots, no loop counts, no call instances) with what the deployed text's bytes
depend on kept beside it: each literal's format, comment and blank lines as list items, trailing
comments, and the layout of `if` and `for`. `Cst.toAst` drops these and gives the Yul syntax of
the vendored semantics, the Yul every proof is about. Layer 2 (`Ir`) of SPEC §5.3: it is syntax
with an erasure, like the rest of this layer; the programs on it (`toCst`, the printer) are in
`Gen`.

## Main definitions
* `CExpr`: decorated expressions (a literal with its format, a variable, a built-in call, a
  user function call).
* `Cst`: decorated statements, `switch` with the text of each case (`CaseFmt`) included;
  `trivia`, `post` and `flush` print, or change the print, without being Yul.
* `CExpr.toExpr`, `toExprL`: erasure of expressions.
* `Cst.toAst`, `toAstL`: erasure of statements; a trivia item erases to no statement, so a
  statement erases to a list.

## Main statements
None (definitions only). The link to the code type is `Midfall.Proofs.Text.toAstL_toCstL`.

## Proof strategy
Not applicable.

## Assumptions
None.

## References
SPEC §9 ("Text", "Text to tree"), §12.1 (the main block); PLAN §3 decision 42. The vendored Yul
syntax is `YulSemantics.Ast` (`vendor/yul-semantics`).
-/
set_option autoImplicit false

namespace Midfall.Ir
open YulSemantics YulSemantics.EVM

/-- Decorated plain Yul expressions: the Yul expression grammar with a format on each literal. -/
inductive CExpr
  /-- A number literal `c`, written as `f` says. -/
  | lit (c : Nat) (f : NumFmt)
  /-- A variable. -/
  | var (x : String)
  /-- A call of an EVM built-in. -/
  | builtin (op : EVM.Op) (args : List CExpr)
  /-- A call of a user function (a helper). -/
  | call (f : String) (args : List CExpr)
  /-- The call `e` with each argument on its own line; erases as `e` (`PExpr.brk`). -/
  | brk (e : CExpr)
  /-- `k` spaces, then `e`; erases as `e` (`PExpr.pad`). -/
  | pad (k : Nat) (e : CExpr)
  /-- The comment lines `t`, then `e` on a line of its own; erases as `e` (`PExpr.note`). -/
  | note (t : List String) (e : CExpr)

/-- Decorated plain Yul statements. Comment and blank lines are list items, as in a concrete
    syntax tree, so a statement list keeps them in place. -/
inductive Cst
  /-- `let xs := e`, or `let xs` without a value. -/
  | letDecl (xs : List String) (e : Option CExpr)
  /-- `xs := e`. -/
  | assign (xs : List String) (e : CExpr)
  /-- An expression statement. -/
  | expr (e : CExpr)
  /-- `{ body }`, on several lines. -/
  | block (body : List Cst)
  /-- `if c { body }`; `flat`: the whole statement on one line. -/
  | cond (c : CExpr) (body : List Cst) (flat : Bool)
  /-- `for { init } c { post } { body }`, laid out as `lay` says. -/
  | forLoop (init : List Cst) (c : CExpr) (post body : List Cst) (lay : ForLayout)
  /-- `function name(params) -> rets { body }`. -/
  | funDef (name : String) (params rets : List String) (body : List Cst)
  /-- `switch e case key 0 { arm 0 } … default { arm n }`: `n` cases, then the default. `fmt j` is
      the text of case `j`, `fmt n` that of the default. Every switch of the contract has a
      default, so there is no form without. -/
  | switch (e : CExpr) (n : Nat) (key : Nat → Nat) (arm : Nat → List Cst) (fmt : Nat → CaseFmt)
  /-- `leave`. -/
  | leave
  /-- A line that is not Yul (a comment, a blank line); erases to no statement. -/
  | trivia (t : Trivia)
  /-- `c`, then `gap` spaces and `// s` after its last line; erases as `c`. -/
  | post (gap : Nat) (s : String) (c : Cst)
  /-- `c` with every line at the current indentation; erases as `c` (`PCode.flush`). -/
  | flush (c : Cst)

mutual
/-- Erase an expression's decorations: the formats go, the values stay. -/
def CExpr.toExpr : CExpr → Expr EVM.Op
  | .lit c _ => .lit (.number c)
  | .var x => .var x
  | .builtin o as => .builtin o (toExprL as)
  | .call f as => .call f (toExprL as)
  | .brk e | .pad _ e | .note _ e => e.toExpr
/-- Erase a list of expressions, one by one. -/
def toExprL : List CExpr → List (Expr EVM.Op)
  | [] => []
  | e :: es => e.toExpr :: toExprL es
end

mutual
/-- Erase a statement: no statement for a trivia item, one statement otherwise (`post` and `flush`
    erase as the statement they decorate). -/
def Cst.toAst : Cst → List (Stmt EVM.Op)
  | .letDecl xs e => [.letDecl xs (e.map CExpr.toExpr)]
  | .assign xs e => [.assign xs e.toExpr]
  | .expr e => [.exprStmt e.toExpr]
  | .block b => [.block (toAstL b)]
  | .cond c b _ => [.cond c.toExpr (toAstL b)]
  | .forLoop i c p b _ => [.forLoop (toAstL i) c.toExpr (toAstL p) (toAstL b)]
  | .funDef f ps rs b => [.funDef f ps rs (toAstL b)]
  | .switch e n key arm _ => [.switch e.toExpr ((List.range n).map fun j =>
      (.number (key j), toAstL (arm j))) (some (toAstL (arm n)))]
  | .leave => [.leave]
  | .trivia _ => []
  | .post _ _ c => c.toAst
  | .flush c => c.toAst
/-- Erase a statement list: the concatenation of the erasures. -/
def toAstL : List Cst → List (Stmt EVM.Op)
  | [] => []
  | c :: cs => c.toAst ++ toAstL cs
end

end Midfall.Ir
