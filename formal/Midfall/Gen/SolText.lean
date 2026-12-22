import Midfall.Gen.Print

/-!
# Midfall.Gen.SolText: a Solidity contract as a list of lines

## Purpose
The verifier and key contracts are Solidity around assembly blocks. The assembly is a tree
(`Midfall.Ir.Cst`), printed by the one printer. The Solidity around it is not Yul and has no tree;
this file gives it the structure it does have. A contract is a list of `SolLine`s, each of which is
* **fixed text**, a line of the template that no circuit changes;
* **a line with one hole**: the contract's header (the hole is its name) or a constant (the hole is
  its value, written in one of three formats);
* **the body of an assembly block**, a tree with its indentation.

The structure is there for the statement `PrintedText` (PLAN §3, decision 59): a reader of the
printed text can compare it with the fixed lines, read each hole back between two fixed strings, and
parse each assembly body on its own. A line's text depends on nothing but its constructor's fields.
Layer 3 (`Gen`) of SPEC §5.3.

The file also has the operations of the template engine (Askama) that decide how partials and
conditional sections land in the output: `includeAt`, `whenL`.

## Main definitions
* `HoleFmt`, `SolConst`: how a constant's value is written; a constant.
* `SolLine`, `SolLine.lines`: a line of a contract, and its text.
* `solLines`, `solText`: the lines and the text of a contract.
* `constTable`: the names and values a contract declares.
* `docL`, `cmtL`: fixed lines `/// …` and `// …`.
* `asmBlock`: an assembly block. `includeAt`, `whenL`: a partial, a conditional section.
* `hexPadded`, `padded`: the template filter `hex_padded`, in text and in trees.
* `solIdent`: whether a string can be a contract's name.

## Main statements
None (a program; tested by comparison with the generator's outputs).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
SPEC §9 ("Text"); PLAN §3 decisions 42 and 59. Rust: the filters `hex` and `hex_padded` at
`proofs/solidity-verifier/src/lowering/render/models.rs:907-926`; the templates under
`proofs/solidity-verifier/templates`.
-/
set_option autoImplicit false

namespace Midfall.Gen
open Midfall.Ir

/-! ### Holes -/

/-- **The template filter `hex_padded`** (`models.rs:919-926`): `0x` and the lowercase hexadecimal
    digits of `n`, with zeros in front up to `w` digits. `w` is a minimum: a longer number keeps
    all its digits, even an odd number of them, where the filter `hex` (`NumFmt.hexEven`) always
    writes an even number (`0x344` here, `0x0344` there). -/
def hexPadded (w n : Nat) : String := NumFmt.show n (.hexPad w)

/-- The literal `n` in a tree, written by `hexPadded w`. -/
def padded (w n : Nat) : CExpr := .lit n (.hexPad w)

/-- How the value of a constant is written. Each format writes different numbers differently, so the
    number can be read back. -/
inductive HoleFmt
  /-- Decimal: lengths in bytes. -/
  | dec
  /-- The filter `hex`, an even number of digits: addresses. `Ptr`'s `Display` writes the same. -/
  | hex
  /-- The filter `hex_padded(w)`, at least `w` digits: 256-bit words, with `w = 64`. -/
  | padded (w : Nat)
  deriving DecidableEq, Repr

/-- The number `n` in a format. -/
def HoleFmt.show : HoleFmt → Nat → String
  | .dec, n => toString n
  | .hex, n => NumFmt.show n .hexEven
  | .padded w, n => hexPadded w n

/-- **A constant of the verifier**, `uint256 internal constant NAME = value;`. Only the value is a
    hole: the name and the spacing are the template's. -/
structure SolConst where
  /-- The width the name is right-aligned to. The template lines names up by hand, in groups. -/
  width : Nat
  /-- The name. -/
  name : String
  /-- The value. -/
  val : Nat
  /-- How the value is written. -/
  fmt : HoleFmt := .hex
  /-- The spaces between the name and the equals sign. -/
  after : Nat := 1
  /-- What follows the semicolon on the line: a trailing comment with the spaces before it, or
      nothing. -/
  trail : String := ""
  deriving Repr

/-- The fixed text before a constant's value; four spaces in, as every constant is. -/
def SolConst.before (c : SolConst) : String :=
  "    uint256 internal constant " ++ sp (c.width - c.name.length) ++ c.name ++ sp c.after ++ "= "

/-! ### Lines -/

/-- **A line of a contract**, or the lines of an assembly block's body. -/
inductive SolLine
  /-- A line no circuit changes. -/
  | fixed (s : String)
  /-- `contract NAME {`. The name is the one hole that is a string; see `solIdent`. -/
  | header (name : String)
  /-- A constant. -/
  | const (c : SolConst)
  /-- The body of an assembly block: a tree, printed at indentation `ind`. The lines that open and
      close the block are fixed lines around it (`asmBlock`). -/
  | asm (ind : Nat) (body : List Cst)

/-- **The text of a line**; for an assembly body, its lines, from the printer. -/
def SolLine.lines : SolLine → List String
  | .fixed s => [s]
  | .header name => ["contract " ++ name ++ " {"]
  | .const c => [c.before ++ c.fmt.show c.val ++ ";" ++ c.trail]
  | .asm ind body => linesL ind body

/-- The lines of a contract, or of a part of one. -/
def solLines (ls : List SolLine) : List String := ls.flatMap SolLine.lines

/-- **The text of a contract**: its lines joined by newlines, with no newline after the last. The
    generated files end so: the template engine drops the final newline of a template. -/
def solText (ls : List SolLine) : String := "\n".intercalate (solLines ls)

/-- **The names and values a contract declares**, in order: what a name in the assembly stands for
    (`NumFmt.name`). -/
def constTable (ls : List SolLine) : List (String × Nat) :=
  ls.filterMap fun
    | .const c => some (c.name, c.val)
    | _ => none

/-- `s` can be the name of a contract: a letter, `_` or `$`, then letters, digits, `_` or `$`
    (ASCII). A name that is not of this form could contain a space, a brace or a newline and change
    the meaning of the lines after it. That `s` is not a reserved word is not checked. -/
def solIdent (s : String) : Bool :=
  let start := fun (c : Char) => c.isAlpha || c == '_' || c == '$'
  match s.toList with
  | [] => false
  | c :: cs => start c && cs.all fun c => start c || c.isDigit

/-! ### Fixed lines -/

/-- Lines of fixed text. -/
def fixedL (ls : List String) : List SolLine := ls.map .fixed

/-- An empty line. -/
def blankLine : SolLine := .fixed ""

/-- Documentation lines at indentation `k`: `/// s`, or `///` alone for an empty `s`. -/
def docL (k : Nat) (ls : List String) : List SolLine :=
  ls.map fun s => .fixed (sp k ++ (if s.isEmpty then "///" else "/// " ++ s))

/-- Comment lines at indentation `k`: `// s`, or `//` alone for an empty `s`. -/
def cmtL (k : Nat) (ls : List String) : List SolLine := ls.map fun s => .fixed (sp k ++ cmt s)

/-- **An assembly block** at indentation 8, its body at 12. `safe`: marked `("memory-safe")`, as all
    those of the verifier are and that of the key contract is not. -/
def asmBlock (safe : Bool) (body : List Cst) : List SolLine :=
  [.fixed (if safe then "        assembly (\"memory-safe\") {" else "        assembly {"),
   .asm 12 body,
   .fixed "        }"]

/-! ### What the template engine does -/

/-- **An included partial**: what the tag `{% include "…" %}`, itself indented by `k` spaces, leaves
    in the output for a partial whose first line is `first` and whose other lines are `rest`. The
    template engine copies the text before the tag, the `k` spaces, once, so only the FIRST line is
    moved right; the partial's final newline is dropped. The first line is fixed text in every
    partial. Three oddities of the output come from this:
    * a partial that starts with a tag which trims the text before it (`{%- match … %}`) has an
      empty first line, so the output has a line of `k` spaces and nothing else (`Constants.sol`,
      deployed line 37; `Constructors.sol`, line 251);
    * a partial whose first line is already indented gets twice the indentation on that line
      (`PrecompileSmoke.sol`, line 196).
    See hazard H11 of `docs/generator-inventory.md`. -/
def includeAt (k : Nat) (first : String) (rest : List SolLine) : List SolLine :=
  .fixed (sp k ++ first) :: rest

/-- **A conditional section** of a template made of whole lines, `{%- if b %} … {%- endif %}` (or a
    `match` arm): its lines when `b` holds, no line otherwise. The tags themselves leave nothing,
    because `{%-` trims the newline and the spaces before it. -/
def whenL (b : Bool) (ls : List SolLine) : List SolLine := if b then ls else []

end Midfall.Gen
