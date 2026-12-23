import Midfall.Gen.ToCst
import Midfall.Gen.Print
import Midfall.Ir.Blocks.Quotient.Prologue

/-!
# Midfall.Gen.Quotient: the quotient's text that a statement list does not give

## Purpose
Two things of the quotient's text are outside what `toCstL` and `printL` give. The helper functions
stand before the quotient block, and their last line carries the first comment line of the block:
they come from an included template file, whose last newline is dropped. And generated lines (the
native bodies, the identities computed inline, the trash identities) are written by Rust without
indentation and indented alike by the template, whatever their nesting. Layer 3 (`Gen`) of
SPEC §5.3.

## Main definitions
* `quotientHelpersC`: the helpers before the quotient block, with the rule that follows them.
* `printFlat`: a statement list printed with one indentation for every line.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None. `printFlat` prints the tree that `printL` prints, with other spaces at the start of the lines;
the tokens are the same.

## References
Template `partials/quotient_numerator/QuotientHelpers.yul`; `QuotientNumeratorBlock.yul` lines
143–147, 1068–1070, 1093–1095, 1201–1205 (the loops that print generated lines);
`docs/generator-inventory.md`, hazard H11. Deployed lines 1314–1335.
-/
set_option autoImplicit false

namespace Midfall.Gen
open Midfall.Ir Midfall.Ir.Qvm

/-- **The quotient's helpers** and the first line of the comment after them. `fs` are the helpers
    the circuit's lines call, in the template's order: `q_pow5` (`qPow5PF`), `q_limb7`,
    `q_limb7_wide` (Rust `quotient_pow5_helper`, `quotient_limb7_helper`,
    `quotient_wide_limb7_helper`). The rule `bar` continues the last line, twelve spaces after it:
    the brace of the last helper, or the comment `// numerator block.` when there is none. -/
def quotientHelpersC (fs : List PFn) : List Cst :=
  postLast 12 bar (Comments.Quotient.helpers.map .trivia ++ fs.flatMap PFn.toCst)

/-- **Print statements as Rust's generated lines are printed**: every line at indentation `ind`,
    nested or not. -/
def printFlat (ind : Nat) (cs : List Cst) : String :=
  "\n".intercalate ((linesL 0 cs).map fun l => sp ind ++ unindent l)

end Midfall.Gen
