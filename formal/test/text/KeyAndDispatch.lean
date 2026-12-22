import Midfall.Gen.Print
import Midfall.Gen.ToCst
import Midfall.Ir.Blocks.VkLoad
import Midfall.Ir.Blocks.Quotient.Dispatch

/-!
# KeyAndDispatch: the text comparisons of the key load and of the interpreter's dispatch

## Purpose
Tests 9 and 10 of `midfall-text-test` (`NightfallText.lean`): what the builders
`Midfall.Ir.Blocks.VkLoad` and `Midfall.Ir.Blocks.Quotient.Dispatch` print, against lines of the
deployed contract. They exercise the texts of the read-only constructs: a call with one argument
per line, `extcodecopy` with a named length, a `switch` with a comment before each case, a
`default` on several lines.

## Main definitions
* `nightfallKey`: the deployed contract's key plan.
* `sizeCheck`: the statement on `calldatasize()`, as a tree.
* `keySection`: the whole key section as trees, that statement included.
* `smallLoop`: the lines of the interpreter loop with the six small arms.
* `keyAndDispatchComparisons`: the comparisons, for `NightfallText.lean`.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
SPEC §7.1, §9 ("Text"). Deployed contract lines 810–897, 1608–1666, 2476–2480.
-/
set_option autoImplicit false

namespace Midfall.TextTest
open YulSemantics YulSemantics.EVM Midfall.Ir Midfall.Gen

/-- The deployed contract's key plan (constants at lines 44–83 and the literals of the text). The
    two hashes are printed by name only, so they are 0 here. -/
def nightfallKey : VkLoadPlan where
  vkA := 0x2700
  words := 17056 / 32
  codehash := 0
  numInstances := 19
  k := 21
  hasAcc := 1
  accOffset := 11
  accLimbs := 7
  accBits := 56
  certHash := 0
  proofLen := 0x1e60
  proofLenC := 0x44
  numInstanceC := 0x1ec4

/-- Lines 872–878: `success := and(success, eq(calldatasize(), add(INSTANCE_CPTR, 0x0260)))`, one
    argument of `and` per line. A tree, not code: the code type has no `calldatasize()`. -/
def sizeCheck : List Cst :=
  [.trivia (c' "Calldata must contain exactly the ABI selector, proof bytes,"),
   .trivia (c' "instance-array length, and generated number of instance"),
   .trivia (c' "words. Any trailing bytes fail closed."),
   .assign ["success"] (.brk (.builtin .and [.var "success",
     .builtin .eq [.builtin .calldatasize [],
       .builtin .add [.lit 0x1ee4 (.name "INSTANCE_CPTR"), .lit (19 * 32) .hexEven]]]))]

/-- Lines 810–897: the key section and the accumulator's early check. Everything but `sizeCheck` is
    the builders' code. -/
def keySection : List Cst :=
  vkBanner.map .trivia ++
  [.block (toCstL (vkKeyPC nightfallKey ++ vkHeaderPC nightfallKey ++ vkAbiPC nightfallKey) ++
    sizeCheck ++ vkEndPC.toCst)] ++
  toCstL (accPrecheckPC [])

/-- The lines of the interpreter loop with the six small arms and the default. One iteration; the
    annotations are not printed and are 0. -/
def smallLoop : List String :=
  linesL 16 (dispatchPC 1 fun _ => ⟨0, 0, 0, "data", 0, 0, 0⟩).toCst

/-- Tests 9 and 10. 9b cuts the block's closing brace (the print's last line), because the deployed
    block goes on with `sizeCheck`. 10a keeps the loop's lines up to the closing brace of the sixth
    arm, that is, all but the last five: the deployed switch goes on with five more arms there.
    10b is those last five lines: the default, the end of the loop. -/
def keyAndDispatchComparisons : List (String × Nat × Nat × String) :=
  let lines := fun (ls : List String) => "\n".intercalate ls
  [("9a key check and load", 827, 843, printL 16 (toCstL (vkKeyPC nightfallKey))),
   ("9b key block, as code", 810, 871, lines (linesL 12 (vkHeadPC nightfallKey).toCst).dropLast),
   ("9c key section", 810, 897, printL 12 keySection),
   ("10a loop, six arms", 1608, 1666, lines (smallLoop.take (smallLoop.length - 5))),
   ("10b default, loop end", 2476, 2480, lines (smallLoop.drop (smallLoop.length - 5)))]

end Midfall.TextTest
