import Midfall.Gen.Print
import Midfall.Gen.ToCst
import Midfall.Ir.Blocks.VkLoad
import Midfall.Ir.Blocks.Quotient.Block

/-!
# KeyAndDispatch: the text comparisons of the key section and of the quotient interpreter

## Purpose
Tests 9 and 10 of `midfall-text-test` (`NightfallText.lean`): what the builders
`Midfall.Ir.Blocks.VkLoad` and `Midfall.Ir.Blocks.Quotient` print, against lines of the deployed
contract. Test 10 prints `qBlockPC`, the value whose code the interpreter's theorems are about,
once, and compares every line of it.

## Main definitions
* `nightfallKey`: the deployed contract's key plan.
* `nightfallQuotient`, `progOfLen`: the interpreter's memory map, and a program of the deployed
  length.
* `interpreterLines`: the printed interpreter block, without the native bodies.
* `interpreterRanges`: where its lines stand in the deployed contract.
* `keyAndDispatchComparisons`: the comparisons, for `NightfallText.lean`.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
SPEC §7.1, §9 ("Text"). Deployed contract lines 810–897 and 1412–2486.
-/
set_option autoImplicit false

namespace Midfall.TextTest
open YulSemantics YulSemantics.EVM Midfall.Ir Midfall.Ir.Qvm Midfall.Gen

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
  instanceC := 0x1ee4

/-- **The deployed interpreter's memory map.** The payload's words are not printed, only their
    number moves the addresses, so they are 0 here. -/
def nightfallQuotient : QCfg where
  base := 0x2700                                 -- `VK_MPTR`
  pre := List.replicate ((0x4140 - 0x2700) / 32) 0 -- up to the program (line 1434)
  chead := (0x2b00 - 0x2700) / 32                -- the constant table (line 1431)
  ndata := (0xa1e0 - 0x69a0) / 32                -- from the first challenge to the buckets
  yIdx := (0x6a20 - 0x69a0) / 32                 -- `Y_MPTR`
  nsel := 10                                     -- up to the accumulator (line 1439)
  ngap := 1                                      -- up to the powers (line 1459)
  npow := 49                                     -- up to the stack (line 1583)
  nstack := 0                                    -- not printed
  tail := Array.replicate (17056 - (0x4140 - 0x2700) - 0x11e0) 0 -- up to the payload's end
  nident := 4

/-- **A program of `n` bytes with the deployed program's opcodes**: one instruction of each, then
    negations. The text shows the program's length and one arm per opcode it has, not its bytes. -/
def progOfLen (n : Nat) : List QInstr :=
  let each : List QInstr := [.pushMem 0, .add, .neg, .mulConstU8 0, .addMemU16 0, .mulMemU16 0,
    .modarith7 ⟨none, none, [], [], [], [], []⟩, .native .perm, .native .lookup, .native (.ident 0),
    .foldSelector 0 0]
  each ++ List.replicate (n - (encodeProg each).length) .neg

/-- **The lines of the interpreter block** `qBlockPC`, with a marker for the body of each native
    arm, and the markers' lines dropped. -/
def interpreterLines : List String :=
  let body : NK → List PCode := fun _ => [.letE "NATIVE_BODY" (pd 0)]
  (linesL 16 (toCstL (qBlockPC nightfallQuotient (progOfLen 0x11cf) 0 body))).filter fun l =>
    (l.splitOn "NATIVE_BODY").length = 1

/-- **Where the block's lines stand in the deployed contract**, in the block's order: tag, first
    and last line. Between two ranges that do not follow each other stands code the block does not
    contain: other phases (844–1411), the bucket and power loops and the identities computed inline
    (1440–1564), the native bodies (1861–1955, 1976–2147 and one in each inner case). -/
def interpreterRanges : List (String × Nat × Nat) :=
  [("10a key check and load", 827, 843), ("10b first registers", 1412, 1439),
   ("10c machine registers", 1565, 1587), ("10d comments before the loop", 1588, 1607),
   ("10e loop head, fetch", 1608, 1616), ("10f arm 0x05", 1617, 1630),
   ("10g arm 0x06", 1631, 1637), ("10h arm 0x08", 1638, 1643), ("10i arm 0x0d", 1644, 1651),
   ("10j arm 0x10", 1652, 1659), ("10k arm 0x11", 1660, 1666), ("10l arm 0x21", 1667, 1840),
   ("10m arm 0x19 to its body", 1841, 1860), ("10n arm 0x19, end", 1956, 1956),
   ("10o arm 0x1f to its body", 1957, 1975), ("10p arm 0x1f, end", 2148, 2148),
   ("10q arm 0x1b to identity 0", 2149, 2168), ("10r to identity 1", 2314, 2315),
   ("10s to identity 2", 2365, 2366), ("10t to identity 3", 2404, 2405),
   ("10u inner default, end", 2443, 2445), ("10v arm 0x0b", 2446, 2475),
   ("10w default, loop end", 2476, 2480), ("10x guards after the loop", 2481, 2486)]

/-- Cuts printed lines into the given ranges, in order; the last range takes every line left, so
    that no printed line escapes the comparison. -/
def cut : List (String × Nat × Nat) → List String → List (String × Nat × Nat × String)
  | [], _ => []
  | [(t, a, b)], ls => [(t, a, b, "\n".intercalate ls)]
  | (t, a, b) :: rs, ls =>
      (t, a, b, "\n".intercalate (ls.take (b - a + 1))) :: cut rs (ls.drop (b - a + 1))

/-- Tests 9 and 10. 9b is a part of 9c: the key's block alone, and with the accumulator's early
    check after it. -/
def keyAndDispatchComparisons : List (String × Nat × Nat × String) :=
  [("9a key check and load", 827, 843, printL 16 (toCstL (vkKeyPC 0x2700 (17056 / 32) 0))),
   ("9b key block", 810, 882, printL 12 (vkLoadPC nightfallKey).toCst),
   ("9c key section", 810, 897,
     printL 12 (toCstL (vkLoadPC nightfallKey :: accPrecheckPC [])))] ++
  cut interpreterRanges interpreterLines

end Midfall.TextTest
