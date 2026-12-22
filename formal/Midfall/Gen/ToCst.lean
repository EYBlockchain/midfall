import Midfall.Ir.PCode

/-!
# Midfall.Gen.ToCst: from decorated code to the decorated Yul tree

## Purpose
Drops the annotations of a decorated code value (`Midfall.Ir.PCode`: slots, loop counts and
per-iteration bodies, call instances, call sites) and keeps the decorations, giving the tree the
printer prints (`Midfall.Ir.Cst`). Together with `PCode.toACode`, which drops the decorations
instead, it is how one value written by a builder becomes both the code the proofs are about and
the text that is printed (SPEC §9, "Text"; PLAN §3 decision 42). Layer 3 (`Gen`) of SPEC §5.3;
that the two erasures meet is `Midfall.Proofs.Text.toAstL_toCstL`.

## Main definitions
* `PExpr.toCExpr`: the tree of an expression (`mload`, `calldataload`, `keccak256` and the
  operators become built-in calls).
* `RomOp.wrapC`: the operator around a read-only read.
* `revertC`, `PCallIO.scC`, `PCallIO.lenC`: the trees of `revert(0, 0)`, of the `staticcall`
  and of the output-length test.
* `postLast`: a trailing comment on the last item of a list.
* `PCode.toCst`, `toCstL`: the tree of a statement and of a list; a loop prints iteration 0.
* `PFn.toCst`: the tree of a helper definition, leading trivia then one `function`.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
SPEC §9 ("Text"), §5.3 (the code type and its erasure `ACode.emit`, which `toCst` follows case by
case); PLAN §3 decision 42.
-/
set_option autoImplicit false

namespace Midfall.Gen
open YulSemantics YulSemantics.EVM Midfall.Ir

/-- The tree of a read-only read's operator around the load `m`: as `RomOp.wrap`, with the
    operator's number in decimal. -/
def _root_.Midfall.Ir.RomOp.wrapC : RomOp → CExpr → CExpr
  | .word, m => m
  | .byte0, m => .builtin .byte [.lit 0 .dec, m]
  | .top k, m => .builtin .shr [.lit (8 * (32 - k)) .dec, m]

/-- The tree of an expression: as `AExpr.toYul`, with each literal's format kept. -/
def _root_.Midfall.Ir.PExpr.toCExpr : PExpr → CExpr
  | .lit c f => .lit c f
  | .var x => .var x
  | .load a _ _ => .builtin .mload [a.toCExpr]
  | .cd a => .builtin .calldataload [a.toCExpr]
  | .op1 o a => .builtin o.yul [a.toCExpr]
  | .op2 o a b => .builtin o.yul [a.toCExpr, b.toCExpr]
  | .op3 o a b n => .builtin o.yul [a.toCExpr, b.toCExpr, n.toCExpr]
  | .keccak a n _ _ _ => .builtin .keccak256 [a.toCExpr, n.toCExpr]
  | .rom o a _ => o.wrapC (.builtin .mload [a.toCExpr])
  | .ext o a => .builtin o.yul [a.toCExpr]
  | .cdsize => .builtin .calldatasize []
  | .brk e => .brk e.toCExpr
  | .pad k e => .pad k e.toCExpr
  | .note t e => .note t e.toCExpr

/-- **The tree with a call in the place of a variable** (`AExpr.toYulAt`): the variable `h` is
    printed as the expression `c`. -/
def _root_.Midfall.Ir.PExpr.toCExprAt (h : String) (c : CExpr) : PExpr → CExpr
  | .lit k f => .lit k f
  | .var x => if x = h then c else .var x
  | .load a _ _ => .builtin .mload [a.toCExprAt h c]
  | .cd a => .builtin .calldataload [a.toCExprAt h c]
  | .op1 o a => .builtin o.yul [a.toCExprAt h c]
  | .op2 o a b => .builtin o.yul [a.toCExprAt h c, b.toCExprAt h c]
  | .op3 o a b n => .builtin o.yul [a.toCExprAt h c, b.toCExprAt h c, n.toCExprAt h c]
  | .keccak a n _ _ _ => .builtin .keccak256 [a.toCExprAt h c, n.toCExprAt h c]
  | .rom o a _ => o.wrapC (.builtin .mload [a.toCExprAt h c])
  | .ext o a => .builtin o.yul [a.toCExprAt h c]
  | .cdsize => .builtin .calldatasize []
  | .brk e => .brk (e.toCExprAt h c)
  | .pad k e => .pad k (e.toCExprAt h c)
  | .note t e => .note t (e.toCExprAt h c)

/-- `revert(0, 0)`, with decimal zeros. -/
def revertC : Cst := .expr (.builtin .revert [.lit 0 .dec, .lit 0 .dec])

/-- The input length of a precompile call: `inL`, or the literal `32·inW` in its format. -/
def _root_.Midfall.Ir.PCallIO.inC (io : PCallIO) : CExpr :=
  match io.inL with
  | some e => e.toCExpr
  | none => .lit (32 * io.inW) io.inF

/-- `staticcall(gas(), A, in, 32·inW, out, 32·outW)`, each number in its format. -/
def _root_.Midfall.Ir.PCallIO.scC (io : PCallIO) : CExpr :=
  .builtin .staticcall [.builtin .gas [], .lit io.addr io.addrF, io.inE.toCExpr,
    io.inC, io.outE.toCExpr, .lit (32 * io.outW) io.outF]

/-- `eq(returndatasize(), 32·outW)`. -/
def _root_.Midfall.Ir.PCallIO.lenC (io : PCallIO) : CExpr :=
  .builtin .eq [.builtin .returndatasize [], .lit (32 * io.outW) io.outF]

/-- Put the trailing comment `gap` spaces and `// s` on the last item of a list (none if the list
    is empty). -/
def postLast (g : Nat) (s : String) : List Cst → List Cst
  | [] => []
  | [c] => [.post g s c]
  | c :: cs => c :: postLast g s cs

/-- Mark the value of the first item, a `let` or an assignment, to be printed with each argument on
    its own line (`PCode.brkRhs`); any other item, and the items after it, are unchanged. -/
def brkFirst : List Cst → List Cst
  | .letDecl xs (some e) :: cs => .letDecl xs (some (.brk e)) :: cs
  | .assign xs e :: cs => .assign xs (.brk e) :: cs
  | cs => cs

mutual
/-- **The tree of a statement**, following `ACode.emit` case by case: a loop prints its init, `post
    0` and `body 0`; a helper call prints the call, not the instance; `pre` gives trivia items
    before the statement's items, `after` puts them behind, `post` decorates the last item, and
    `flush` every item. -/
def _root_.Midfall.Ir.PCode.toCst : PCode → List Cst
  | .letE x e => [.letDecl [x] (some e.toCExpr)]
  | .let0 x => [.letDecl [x] none]
  | .assign x e => [.assign [x] e.toCExpr]
  | .store a _ _ e => [.expr (.builtin .mstore [a.toCExpr, e.toCExpr])]
  | .copyCd d _ _ s w f =>
      [.expr (.builtin .calldatacopy [d.toCExpr, s.toCExpr, .lit (32 * w) f])]
  | .copyM d _ _ s _ _ w f => [.expr (.builtin .mcopy [d.toCExpr, s.toCExpr, .lit (32 * w) f])]
  | .revert0 => [revertC]
  | .block b => [.block (toCstL b)]
  | .ifNZ c b fl => [.cond c.toCExpr (toCstL b) fl]
  | .forN _ init c post body lay =>
      [.forLoop (toCstL init) c.toCExpr (toCstL (post 0)) (toCstL (body 0)) lay]
  | .call d rs f as _ =>
      if d then [.letDecl rs (some (.call f (as.map PExpr.toCExpr)))]
      else if rs = [] then [.expr (.call f (as.map PExpr.toCExpr))]
      else [.assign rs (.call f (as.map PExpr.toCExpr))]
  | .withCall d x h e f as _ =>
      let v := e.toCExprAt h (.call f (as.map PExpr.toCExpr))
      if d then [.letDecl [x] (some v)] else [.assign [x] v]
  | .leave => [.leave]
  | .callRevert _ io => [.cond (.builtin .iszero [io.scC]) [revertC] true,
      .cond (.builtin .iszero [io.lenC]) [revertC] true]
  | .callFlag _ x io => [.assign [x] io.scC, .assign [x] (.builtin .and [.var x, io.lenC])]
  | .ret a _ _ => [.expr (.builtin .ret [a.toCExpr, .lit 32 .hexEven])]
  | .switch e n key arm fmt => [.switch e.toCExpr n key (fun j => toCstL (arm j)) fmt]
  | .codeCopy a d w f =>
      [.expr (.builtin .extcodecopy [a.toCExpr, d.toCExpr, .lit 1 .hexEven, .lit (32 * w) f])]
  | .pop e => [.expr (.builtin .pop [e.toCExpr])]
  | .pre t c => t.map .trivia ++ c.toCst
  | .post g s c => postLast g s c.toCst
  | .brkRhs c => brkFirst c.toCst
  | .flush c => c.toCst.map .flush
  | .after c t => c.toCst ++ t.map .trivia
/-- The tree of a statement list: the concatenation of the statements' trees. -/
def toCstL : List PCode → List Cst
  | [] => []
  | c :: cs => c.toCst ++ toCstL cs
end

/-- The tree of a helper definition: its leading trivia, then one `function`. -/
def _root_.Midfall.Ir.PFn.toCst (f : PFn) : List Cst :=
  f.pre.map .trivia ++ [.funDef f.name f.params f.rets (toCstL f.body)]

end Midfall.Gen
