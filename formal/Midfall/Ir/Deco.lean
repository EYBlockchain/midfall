/-!
# Midfall.Ir.Deco: what the printed bytes depend on beyond the Yul

## Purpose
The decorations shared by the decorated code type (`Midfall.Ir.PCode`) and the decorated Yul tree
(`Midfall.Ir.Cst`): how a number literal is written, the lines that erase to no statement, and
the five layouts of a `for` loop. None of them changes the Yul a tree erases to; they only decide
its text. Layer 2 (`Ir`) of SPEC §5.3; the printer that reads them is `Midfall.Gen.Print`.

## Main definitions
* `NumFmt`: how a literal is written (decimal, the template's `hex` filter, Rust `{:#x}`, or the
  name of a Solidity constant).
* `Trivia`: a comment line, a blank line, a comment shifted right, a line of spaces.
* `ForLayout`: the four `for` layouts of the deployed contract, and the one of the direct quotient.
* `CaseFmt`: how one case of a `switch` is written.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
SPEC §9 ("Text"); PLAN §3 decision 42. The line numbers cited are those of the deployed
`Halo2VerifierFee12345B8.sol` (Nightfall, `fee_12345/block_size_8`). What the bytes depend on is
listed in `docs/contract-improvements.md`, D4; the include indentation is hazard H11 of
`docs/generator-inventory.md`.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- How a number literal is written. The value is kept beside it, so a format never changes the
    number the tree erases to. -/
inductive NumFmt
  /-- Decimal (`32`, `1`). -/
  | dec
  /-- The Askama filter `hex` of the templates: lowercase, an even number of digits
      (`0x0780`, `0x00`). -/
  | hexEven
  /-- Rust's `{:#x}`: lowercase, the fewest digits (`0x780`, `0x0`). -/
  | hexMin
  /-- Rust's `hex_padded(k)`: lowercase, zeros in front up to `k` digits. -/
  | hexPad (k : Nat)
  /-- The name of a Solidity constant standing for the value (`FR_MODULUS`). That the name is
      bound to the value is a condition on the whole text; `Midfall.Gen.textOk` tests it. -/
  | name (s : String)
  /-- `k` more spaces, then the number as `f` writes it: a last argument lined up with the one on
      the line above (deployed lines 539–542, 3431–3434). -/
  | pad (k : Nat) (f : NumFmt)
  deriving DecidableEq, Repr

/-- A line that erases to no statement. -/
inductive Trivia
  /-- `// s` at the current indentation (`//` alone when `s = ""`). -/
  | comment (s : String)
  /-- An empty line. -/
  | blank
  /-- `// s` with `k` more spaces than the current indentation: the first line of an included
      template partial, which takes the include tag's indentation for its first line only
      (hazard H11 of `docs/generator-inventory.md`; lines 317 and 1315 of the deployed
      file). -/
  | shifted (k : Nat) (s : String)
  /-- A line of exactly `k` spaces and nothing else; `k` is absolute, not added to the current
      indentation. In the deployed file every such line holds exactly the indentation of the
      lines around it: line 1605 (16 spaces, in the quotient block, the one inside the assembly
      text) and lines 37, 251, 803, 808, 3487 (4 spaces, in the Solidity outside it). -/
  | spaces (k : Nat)
  deriving DecidableEq, Repr

/-- How a `for` loop is laid out. Below, `ind` is the loop's indentation, `I` the init statements,
    `c` the condition, `P` the post statements, each statement of a one-line block printed
    without its indentation; the body follows at `ind + 4` and `}` closes it at `ind`. -/
inductive ForLayout
  /-- One line, `for { I } c { P } {`; an empty init or post block prints as `{}`. Deployed
      file line 212 (`for { let off := 0 } lt(off, 0x0300) { off := add(off, 0x20) } {`) and
      line 484 (`for {} lt(mptr, sub(mptr_end, 0x20)) {} {`). -/
  | line
  /-- As `line`, but an empty block prints as `{ }`. Line 1608
      (`for { } lt(q_pc, q_end) { } {`). -/
  | lineSp
  /-- Three lines: `for { I }` at `ind`, then `c` at `ind + 4`, then `{ P } {` at `ind + 4`
      (an empty post block prints `{} {`). Lines 996–998, the advice loop
      (`for { let end := add(proof_cptr, 0x0780) }`, `lt(proof_cptr, end)`, `{} {`). -/
  | broken
  /-- `for {` at `ind`; each init statement on its own line at `ind + 8`; `}` at `ind + 4`;
      `c` at `ind + 4`; the post block opens with `{ p1` at `ind + 4`, any further post
      statement on its own line at `ind + 6`, and ` } {` ends the last post line (an empty post
      block prints `{} {` at `ind + 4`). Lines 1289–1295, the instance-evaluation loop. -/
  | tall
  /-- Everything on one line, the body too: `for { I } c { P } { B }`. The direct quotient sets its
      sums to zero with such a loop
      (`for { let q_o := 0 } lt(q_o, 0x2e0) { q_o := add(q_o, 0x20) } { mstore(…, 0) }`). -/
  | flat
  deriving DecidableEq, Repr

/-- How one case of a `switch` (or its default) is written. The case starts at the indentation of
    the `switch` line itself, not four more. -/
structure CaseFmt where
  /-- Trivia lines before the case, after the previous case's closing brace (or after the
      `switch` line for the first case). Line 1617, the comment on opcode `0x05`; lines
      1667–1683, a comment on the arms that follow and then the one on `0x21`. -/
  pre : List Trivia := []
  /-- How the key is written: `case 0x05` (line 1618), `case 0` (line 2168). Not used for the
      default. -/
  key : NumFmt := .hexEven
  /-- The whole case on one line: `default { revert(0, 0) }` (line 2444). Otherwise the body is
      on its own lines, as in the interpreter's `default` (lines 2477–2479). -/
  flat : Bool := false
  deriving DecidableEq, Repr

end Midfall.Ir
