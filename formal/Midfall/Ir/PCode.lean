import Midfall.Ir.Cst
import Midfall.Ir.Check

/-!
# Midfall.Ir.PCode: the code type with decorations, the type builders write

## Purpose
Builders write each block once, as a value of `PCode`: the constructors of the annotated code
type `ACode` (SPEC §5.3), with a format on each literal, layout flags on `if` and `for`, and
decorations that wrap a statement (comment lines before or after it, a comment at its end, its
arguments on lines of their own, all its lines at one indentation). The value
erases two ways: `PCode.toACode` drops the decorations and gives the code every proof is about;
`PCode.toCst` (in `Midfall.Gen.ToCst`) drops the annotations and gives the tree that is printed.
`Midfall.Proofs.Text.toAstL_toCstL` proves that the two meet: the printed tree erases to the
code's Yul. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `PExpr`: `AExpr` with a format on each literal.
* `PCallIO`: `CallIO` with the formats of its three printed numbers.
* `PCode`: the decorated code.
* `PFn`: a helper definition (leading trivia, header, decorated body).
* `PExpr.toAExpr`, `PCallIO.toCallIO`, `PCode.toACode`, `toACodeL`: dropping the decorations.
* `PFn.sig`: a helper's entry in the helper table, its printed body being the erasure of its
  erased body.
* Shorthands for builders: `pv`, `ph`, `pm`, `pd`, `pn`, `padd`, `pmulmod`, `c'`.

## Main statements
* `toACodeL_append`, `toACodeL_map`, `toACodeL_flatMap`: dropping the decorations commutes with
  the list operations builders are written with, so a builder's erasure is computed piece by
  piece (`Midfall.Ir.x4BlockPC_toACode`).

## Proof strategy
Induction on the list.

## Assumptions
None.

## References
SPEC §9 ("Text"), §5.3 (the code type); PLAN §3 decision 42.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- Decorated expressions: `AExpr` with a format on each literal. -/
inductive PExpr
  /-- A literal `c`, written as `f` says. -/
  | lit (c : Nat) (f : NumFmt)
  /-- A variable. -/
  | var (x : String)
  /-- `mload(a)`, where `a` is the address of slot `r[i]`. -/
  | load (a : PExpr) (r : RegionName) (i : Nat)
  /-- `calldataload(a)`. -/
  | cd (a : PExpr)
  /-- A unary operator. -/
  | op1 (o : Op1) (a : PExpr)
  /-- A binary operator. -/
  | op2 (o : Op2) (a b : PExpr)
  /-- A ternary operator. -/
  | op3 (o : Op3) (a b n : PExpr)
  /-- `keccak256(a, n)` over the slots `r[i] … r[i+w-1]`. -/
  | keccak (a n : PExpr) (r : RegionName) (i w : Nat)
  /-- A read of the read-only region (`AExpr.rom`): `mload(a)`, `byte(0, mload(a))` or
      `shr(8 (32 - k), mload(a))`, of value `w`. The operator's number is written in decimal, as
      in the deployed interpreter (`shr(240, mload(q_pc))`). -/
  | rom (o : RomOp) (a : PExpr) (w : Nat)
  /-- `extcodesize(a)` or `extcodehash(a)`. -/
  | ext (o : ExtOp) (a : PExpr)
  /-- `calldatasize()`. -/
  | cdsize
  /-- Decoration: the call `e`, with each argument on its own line, four spaces further in than the
      line the call starts on, and the closing parenthesis back at that line's indentation.
      Deployed lines 836–839, the key check. No effect on a literal or a variable. -/
  | brk (e : PExpr)
  /-- Decoration: `k` more spaces before `e`, an argument lined up with the one on the line above
      (deployed lines 539–542, `mcopy(scratch,              lhs_mptr, …)`). -/
  | pad (k : Nat) (e : PExpr)
  /-- Decoration: the comment lines `t`, then `e` on a line of its own: a comment before an argument
      of a call printed with `brk` (deployed lines 640–641). -/
  | note (t : List String) (e : PExpr)

/-- The static data of a precompile call (`CallIO`), with formats for its three printed
    numbers. -/
structure PCallIO where
  /-- The precompile address. -/
  addr : Nat
  /-- The input address expression. -/
  inE : PExpr
  /-- The input region. -/
  inR : RegionName
  /-- The first input word. -/
  inI : Nat
  /-- The number of input words. -/
  inW : Nat
  /-- The output address expression. -/
  outE : PExpr
  /-- The output region. -/
  outR : RegionName
  /-- The first output word. -/
  outI : Nat
  /-- The number of output words. -/
  outW : Nat
  /-- The printed input length when it is not a literal (`CallIO.inL`). -/
  inL : Option PExpr := none
  /-- How the address is written. -/
  addrF : NumFmt := .hexEven
  /-- How the input length `32·inW` is written (unused with `inL`). -/
  inF : NumFmt := .hexEven
  /-- How the output length `32·outW` is written. -/
  outF : NumFmt := .hexEven

/-- **Decorated code**: `ACode`'s constructors with formats and layout flags, plus five
    decorations (`pre`, `post`, `brkRhs`, `flush`, `after`) that change the text and not the
    code. -/
inductive PCode
  /-- `let x := e`. -/
  | letE (x : String) (e : PExpr)
  /-- `let x`, without a value. -/
  | let0 (x : String)
  /-- `x := e`. -/
  | assign (x : String) (e : PExpr)
  /-- `mstore(a, e)`, where `a` is the address of `r[i]`. -/
  | store (a : PExpr) (r : RegionName) (i : Nat) (e : PExpr)
  /-- `calldatacopy(dst, src, 32·w)` into `r[i …]`; `f` formats the length. -/
  | copyCd (dst : PExpr) (r : RegionName) (i : Nat) (src : PExpr) (w : Nat) (f : NumFmt)
  /-- `mcopy(dst, src, 32·w)` from `r'[i' …]` to `r[i …]`; `f` formats the length. -/
  | copyM (dst : PExpr) (r : RegionName) (i : Nat) (src : PExpr) (r' : RegionName) (i' : Nat)
      (w : Nat) (f : NumFmt)
  /-- `revert(0, 0)`. -/
  | revert0
  /-- `{ body }`. -/
  | block (body : List PCode)
  /-- `if c { body }`; `flat`: on one line. -/
  | ifNZ (c : PExpr) (body : List PCode) (flat : Bool)
  /-- A loop run `n` times; iteration `i` is annotated by `post i` and `body i`, and iteration 0
      is the one printed; laid out as `lay` says. -/
  | forN (n : Nat) (init : List PCode) (c : PExpr) (post body : Nat → List PCode)
      (lay : ForLayout)
  /-- A helper call. The instance (the helper's body annotated for this call site) is not
      printed at the call site, so it is plain `ACode`. -/
  | call (decl : Bool) (rets : List String) (f : String) (args : List PExpr) (inst : List ACode)
  /-- `[let] x := e`, where the variable `h` of `e` is printed as the helper call `f(args)`
      (`ACode.withCall`). -/
  | withCall (decl : Bool) (x h : String) (e : PExpr) (f : String) (args : List PExpr)
      (inst : List ACode)
  /-- `leave`. -/
  | leave
  /-- A precompile call that reverts on failure (two flat `if`s), at call site `site`. -/
  | callRevert (site : Nat) (io : PCallIO)
  /-- A precompile call that sets the flag `x`, at call site `site`. -/
  | callFlag (site : Nat) (x : String) (io : PCallIO)
  /-- `return(a, 0x20)`, where `a` is the address of `r[i]`. -/
  | ret (a : PExpr) (r : RegionName) (i : Nat)
  /-- `switch e case key 0 { arm 0 } … default { arm n }` (`ACode.switch`): `n` cases and the
      default; `fmt j` says how case `j` is written, `fmt n` how the default is. -/
  | switch (e : PExpr) (n : Nat) (key : Nat → Nat) (arm : Nat → List PCode) (fmt : Nat → CaseFmt)
  /-- The key load `extcodecopy(a, dst, 0x01, 32·w)`; `f` formats the length. -/
  | codeCopy (a dst : PExpr) (w : Nat) (f : NumFmt)
  /-- `pop(e)`. -/
  | pop (e : PExpr)
  /-- The trivia lines `t`, then the statement `c`. -/
  | pre (t : List Trivia) (c : PCode)
  /-- The statement `c`, then `gap` spaces and `// s` after its last line. -/
  | post (gap : Nat) (s : String) (c : PCode)
  /-- The statement `c`, an assignment or a `let` whose value is a call, with each argument of that
      call on its own line, as `PExpr.brk` does inside an expression. For the calls that are not
      expressions here: a helper call (deployed lines 675–681) and the first line of a flag call
      (lines 788–795). -/
  | brkRhs (c : PCode)
  /-- The statement `c` with every line at the current indentation, the lines of nested blocks
      included: Rust generates some texts as a list of lines, which the template then indents alike
      (deployed lines 1466–1564, the inline identities; 2495–2687, the trash terms). -/
  | flush (c : PCode)
  /-- The statement `c`, then the trivia lines `t`: comments after the last statement of a block
      (deployed lines 799–800), where `pre` has no statement to attach to. -/
  | after (c : PCode) (t : List Trivia)

/-- A helper definition as builders write it: leading trivia, header, decorated body. -/
structure PFn where
  /-- Trivia lines before `function`. -/
  pre : List Trivia
  /-- The function's name. -/
  name : String
  /-- Parameter names. -/
  params : List String
  /-- Result names. -/
  rets : List String
  /-- The body. -/
  body : List PCode

/-- Drop the formats of an expression. -/
def PExpr.toAExpr : PExpr → AExpr
  | .lit c _ => .lit c
  | .var x => .var x
  | .load a r i => .load a.toAExpr r i
  | .cd a => .cd a.toAExpr
  | .op1 o a => .op1 o a.toAExpr
  | .op2 o a b => .op2 o a.toAExpr b.toAExpr
  | .op3 o a b n => .op3 o a.toAExpr b.toAExpr n.toAExpr
  | .keccak a n r i w => .keccak a.toAExpr n.toAExpr r i w
  | .rom o a w => .rom o a.toAExpr w
  | .ext o a => .ext o a.toAExpr
  | .cdsize => .cdsize
  | .brk e | .pad _ e | .note _ e => e.toAExpr

/-- Drop the formats of a precompile call's static data. -/
def PCallIO.toCallIO (io : PCallIO) : CallIO :=
  ⟨io.addr, io.inE.toAExpr, io.inR, io.inI, io.inW, io.outE.toAExpr, io.outR, io.outI, io.outW,
    io.inL.map PExpr.toAExpr⟩

mutual
/-- **Drop the decorations** of a statement: the code the proofs are about (structural,
    total). The five decorations vanish. -/
def PCode.toACode : PCode → ACode
  | .letE x e => .letE x e.toAExpr
  | .let0 x => .let0 x
  | .assign x e => .assign x e.toAExpr
  | .store a r i e => .store a.toAExpr r i e.toAExpr
  | .copyCd d r i s w _ => .copyCd d.toAExpr r i s.toAExpr w
  | .copyM d r i s r' i' w _ => .copyM d.toAExpr r i s.toAExpr r' i' w
  | .revert0 => .revert0
  | .block b => .block (toACodeL b)
  | .ifNZ c b _ => .ifNZ c.toAExpr (toACodeL b)
  | .forN n init c post body _ =>
      .forN n (toACodeL init) c.toAExpr (fun i => toACodeL (post i)) (fun i => toACodeL (body i))
  | .call d rs f as inst => .call d rs f (as.map PExpr.toAExpr) inst
  | .withCall d x h e f as inst => .withCall d x h e.toAExpr f (as.map PExpr.toAExpr) inst
  | .leave => .leave
  | .callRevert s io => .callRevert s io.toCallIO
  | .callFlag s x io => .callFlag s x io.toCallIO
  | .ret a r i => .ret a.toAExpr r i
  | .switch e n key arm _ => .switch e.toAExpr n key (fun j => toACodeL (arm j))
  | .codeCopy a dst w _ => .codeCopy a.toAExpr dst.toAExpr w
  | .pop e => .pop e.toAExpr
  | .pre _ c => c.toACode
  | .post _ _ c => c.toACode
  | .brkRhs c => c.toACode
  | .flush c => c.toACode
  | .after c _ => c.toACode
/-- Drop the decorations of a statement list, one by one. -/
def toACodeL : List PCode → List ACode
  | [] => []
  | c :: cs => c.toACode :: toACodeL cs
end

/-- Dropping decorations distributes over `++`. Used by the erasure lemmas of `Ir/Blocks`. -/
theorem toACodeL_append : ∀ (a b : List PCode), toACodeL (a ++ b) = toACodeL a ++ toACodeL b
  | [], _ => rfl
  | c :: a, b => by simp only [List.cons_append, toACodeL, toACodeL_append a b]

/-- Dropping decorations commutes with `map`: a list built one statement per index erases one
    statement per index. Used by the erasure lemmas of `Ir/Blocks`. -/
theorem toACodeL_map {α : Type} (f : α → PCode) :
    ∀ (l : List α), toACodeL (l.map f) = l.map (fun a => (f a).toACode)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, toACodeL, toACodeL_map f l]

/-- Dropping decorations commutes with `flatMap`: a list built several statements per index
    erases group by group. Used by the erasure lemmas of `Ir/Blocks`. -/
theorem toACodeL_flatMap {α : Type} (f : α → List PCode) :
    ∀ (l : List α), toACodeL (l.flatMap f) = l.flatMap (fun a => toACodeL (f a))
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, toACodeL_append, toACodeL_flatMap f l]

/-- A helper's entry in the helper table `Fns`: its name, parameters and results, and as printed
    body the erasure of its erased body. -/
def PFn.sig (f : PFn) : String × FnSig :=
  (f.name, ⟨f.params, f.rets, emitL (toACodeL f.body)⟩)

/-! ### Shorthands for builders -/

/-- A variable. -/
abbrev pv (x : String) : PExpr := .var x
/-- A literal written as the templates' `hex` filter writes it (`0x0780`). -/
abbrev ph (k : Nat) : PExpr := .lit k .hexEven
/-- A literal written as Rust's `{:#x}` writes it (`0x780`). -/
abbrev pm (k : Nat) : PExpr := .lit k .hexMin
/-- A decimal literal. -/
abbrev pd (k : Nat) : PExpr := .lit k .dec
/-- The Solidity constant `s`, whose value is `k`. -/
abbrev pn (s : String) (k : Nat) : PExpr := .lit k (.name s)
/-- `add(a, b)`. -/
abbrev padd (a b : PExpr) : PExpr := .op2 .add a b
/-- `mulmod(a, b, n)`. -/
abbrev pmulmod (a b n : PExpr) : PExpr := .op3 .mulmod a b n
/-- A comment line `// s`. -/
abbrev c' (s : String) : Trivia := .comment s

end Midfall.Ir
