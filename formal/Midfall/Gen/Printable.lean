import Midfall.Gen.KeyContract
import Midfall.Gen.Shell
import Midfall.Ir.LoopHead
import Midfall.Spec.Text

/-!
# Midfall.Gen.Printable: when the printed text of a contract reads back as its trees

## Purpose
The printer writes whatever is in a tree: a variable named `let`, a constant's name with a wrong
value beside it, a comment with a line break and code behind it. Each gives a text that means
something else than the tree. This file is the generator's own test against that: `printable` holds
of a contract's lines when every name, number format and comment in its assembly can be written and
read back. `Midfall.Proofs.Text.Printed` proves that it is enough: the reader of
`Midfall.Spec.Text` then finds the trees' tokens in the text. Layer 3 (`Gen`) of SPEC §5.3.

It has one condition that is not about reading back: no loop is left from its init or post block
(`Midfall.Ir.LoopHead`), a case that the Yul semantics leaves out.

It asks more than `badNames` of `Midfall.Gen.Names`, which only compares the names of constants in
the assembly with their declarations, and serves to say which constant is wrong.

## Main definitions
* `nameOk`: a name of a variable or a function. `fmtOk`: a number and its format.
* `exprOk`, `argsOk`, `cstOk`, `cstsOk`: expressions and statements.
* `constOk`: a declaration of a constant.
* `readTable`: what the words of a contract's assembly stand for.
* `printable`: the test of one contract. `textOk`: the test of a generator's output, both contracts.

## Main statements
None (a program).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
SPEC §9 ("Text to tree"); PLAN §3 decisions 59 and 75; `docs/SKELETON.md` §10, "Side conditions".
-/
set_option autoImplicit false

namespace Midfall.Gen
open Midfall.Ir Midfall.Spec.Text

/-- What a word stands for in an assembly block: `T` gives a number to a constant's name. -/
abbrev Table := List (String × Nat)

/-- `x` can be the name of a variable or of a function: it is an identifier (`solIdent`), has no
    meaning of its own in Yul, and is not the name of a constant. -/
def nameOk (T : Table) (x : String) : Bool := solIdent x && !isReserved x && (T.lookup x).isNone

/-- The number `c`, written in the format `f`, is read as `c`. Every number is, in decimal and in
    `hexEven` and `hexMin`. A name must be a constant's, with the value `c`. With `hexPad 0` the
    number 0 would be printed as `0x`, which is no number. -/
def fmtOk (T : Table) (c : Nat) : NumFmt → Bool
  | .name s => solIdent s && T.lookup s == some c
  | .hexPad k => k != 0 || c != 0
  | .pad _ f => fmtOk T c f
  | _ => true

/-- A comment that ends at the end of its line and tells solc nothing (`isInert`). -/
def noteOk (s : String) : Bool := isInert s.toList

mutual
/-- The expression can be written and read back. `cm`: comments may be printed here; they may not
    where the printer puts several statements on one line, because a comment would hide those behind
    it. -/
def exprOk (T : Table) (cm : Bool) : CExpr → Bool
  | .lit c f => fmtOk T c f
  | .var x => nameOk T x
  | .builtin _ as => argsOk T cm as
  | .call f as => nameOk T f && argsOk T cm as
  | .brk e | .pad _ e => exprOk T cm e
  | .note t e => (cm || t.isEmpty) && t.all noteOk && exprOk T cm e
/-- The same for each of a list. -/
def argsOk (T : Table) (cm : Bool) : List CExpr → Bool
  | [] => true
  | e :: es => exprOk T cm e && argsOk T cm es
end

/-- The trivia line can be printed: not a comment where there may be none. -/
def triviaOk (cm : Bool) : Trivia → Bool
  | .comment s | .shifted _ s => cm && noteOk s
  | .blank | .spaces _ => true

mutual
/-- The statement can be written and read back. A loop's condition is always printed on one line,
    without its comments. A loop's init block is put on one line but for the layout `tall`, and its
    post block always gets something behind its last line, so the post block may have no comment
    (one before its last line would do no harm in the layout `tall`; it is refused too).

    The last two conditions on a loop are not about the text: no `leave`, `break` or `continue` ends
    its init or post block (`Midfall.Ir.noJumpL`), because the Yul semantics has no rule for that,
    while solc compiles a `leave` there. They are here because this test visits every loop of every
    assembly block. No builder writes such a loop (`Midfall.Proofs.Coverage.Text.codeOk_forN`). -/
def cstOk (T : Table) (cm : Bool) : Cst → Bool
  | .letDecl xs e => !xs.isEmpty && xs.all (nameOk T) &&
      (match e with | some e => exprOk T cm e | none => true)
  | .assign xs e => !xs.isEmpty && xs.all (nameOk T) && exprOk T cm e
  | .expr e => exprOk T cm e
  | .block b => cstsOk T cm b
  | .cond c b fl => exprOk T cm c && cstsOk T (cm && !fl) b
  | .forLoop i c p b lay => cstsOk T (cm && lay == .tall) i && exprOk T true c &&
      cstsOk T false p && cstsOk T (cm && lay != .flat) b && noJumpL (toAstL i) &&
      noJumpL (toAstL p)
  | .funDef f ps rs b => nameOk T f && ps.all (nameOk T) && rs.all (nameOk T) && cstsOk T cm b
  | .switch e n key arm fmt => exprOk T cm e && ((List.range n).all fun j =>
      (fmt j).pre.all (triviaOk cm) && fmtOk T (key j) (fmt j).key &&
        cstsOk T (cm && !(fmt j).flat) (arm j)) &&
      (fmt n).pre.all (triviaOk cm) && cstsOk T (cm && !(fmt n).flat) (arm n)
  | .leave => true
  | .trivia t => triviaOk cm t
  | .post _ s c => cm && noteOk s && cstOk T cm c
  | .flush c => cstOk T cm c
/-- The same for each of a list. -/
def cstsOk (T : Table) (cm : Bool) : List Cst → Bool
  | [] => true
  | c :: cs => cstOk T cm c && cstsOk T cm cs
end

/-- What the words of a contract's assembly stand for: its constants, and Yul's own `true` and
    `false`. -/
def readTable (ls : List SolLine) : Table := asmTable (constTable ls)

/-- **The declaration of a constant is read back**: its name is an identifier and no word of Yul's,
    its value is written as a number, and after the semicolon comes nothing but a comment. -/
def constOk (c : SolConst) : Bool :=
  solIdent c.name && !isReserved c.name &&
  (match c.fmt with | .padded w => fmtOk [] c.val (.hexPad w) | _ => true) &&
  !c.trail.toList.contains '\n' && (dropComment c.trail.toList).all (· == ' ')

/-- **The text of a contract reads back as its trees**: its name is an identifier, its constants are
    declared as the reader expects them, none twice or with the name of a variable, every fixed line
    is one line whose comment, if it has one, tells solc nothing, and every assembly body can be
    written and read back with these constants. The generator runs this test and refuses a contract
    that fails it. -/
def printable (ls : List SolLine) : Bool :=
  decide (namesInScope (constTable ls)).Nodup &&
  ls.all fun
    | .fixed s => isInert s.toList
    | .header name => solIdent name
    | .const c => constOk c
    | .asm _ body => cstsOk (readTable ls) true body

/-- **What the generator tests before it returns two texts**, printed from the plan `P`, the tree
    `main` of the main block and the key `K`:
    * both contracts are printable;
    * the verifier is of the version that the reader and the theorems are about: a key contract of
      its own, the quotient computed in place, no trace logs, no gas checkpoints;
    * the key's sections fill its payload and its words are words, which `KeyPlan.of` tests too. -/
def textOk (P : ShellPlan) (main : List Cst) (K : KeyPlan) : Bool :=
  printable (shellLines P main) && P.pins.vkCodehash.isSome && P.pins.quotient.isNone &&
    !P.trace && !P.gasCheckpoints &&
    printable (keyLines K) && K.size == K.words.size && K.words.toList.all (· < 2 ^ 256)

end Midfall.Gen
