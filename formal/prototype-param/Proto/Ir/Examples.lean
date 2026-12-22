import Proto.Ir.Prog

/-!
# Proto.Ir.Examples: overlapping regions, one bad ordering, one good ordering

## Purpose
Shows that `Prog.wf` polices overlapping regions (SPEC §5.2): with `tmp` placed on top of
`evals[1]`, writing `tmp` before the last read of `evals[1]` is refused, and the other order is
accepted. Both are decided by computation.

## Main definitions
* `exLayout`: `evals` = 4 words at `0x200`; `tmp` = 2 words at `0x220` (so `tmp[0]` is
  `evals[1]`); `out` = 2 words at `0x300`.
* `exD0`, `exK0`: initially meaningful slots (`r`, `proof_cptr`) and the known cursor `0x44`.
* `goodProg`, `badProg`: the same four blocks, the last two swapped.

## Main statements
* `goodProg_wf`: the good order is well formed.
* `badProg_not_wf`: the bad order is not (it writes `tmp[0]`, destroying `evals[1]`, then reads
  `evals[1]`).

## Proof strategy
`decide`: `Prog.wf` is a Boolean function on concrete data.

## Assumptions
None.

## References
SPEC §5.2, §5.5.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM

/-- The regions of the example layout (see the module header). -/
def exRegion (r : RegionName) : Region :=
  if r = "evals" then ⟨0x200, 4⟩
  else if r = "tmp" then ⟨0x220, 2⟩
  else if r = "out" then ⟨0x300, 2⟩
  else ⟨0, 0⟩

/-- The example layout, with `tmp` overlapping `evals`. -/
def exLayout : Layout where
  region := exRegion
  bounded := by
    intro r
    simp only [exRegion]
    by_cases h1 : r = "evals" <;> by_cases h2 : r = "tmp" <;> by_cases h3 : r = "out" <;>
      simp [h1, h2, h3]

/-- Slots meaningful at the start: the modulus and the cursor. -/
def exD0 : List Slot := [.var "r", .var "proof_cptr"]
/-- Known at the start: the cursor is `0x44`. -/
def exK0 : Known := [(.var "proof_cptr", BitVec.ofNat 256 0x44)]

/-- Check one word, read 4 evaluations, `out[0] := evals[1]·evals[2]`, then
    `tmp[0] := evals[0] + 1` (overwriting `evals[1]`, which is no longer needed). -/
def goodProg : Prog :=
  [ .check 0x04 ("out", 1),
    .readEvals "evals" 4 0x44,
    .arith ("out", 0) (.mul (.slot (.mem "evals" 1)) (.slot (.mem "evals" 2))),
    .arith ("tmp", 0) (.add (.slot (.mem "evals" 0)) (.const 1)) ]

/-- As `goodProg` with the last two blocks swapped: `evals[1]` is read after `tmp[0]` destroyed it. -/
def badProg : Prog :=
  [ .check 0x04 ("out", 1),
    .readEvals "evals" 4 0x44,
    .arith ("tmp", 0) (.add (.slot (.mem "evals" 0)) (.const 1)),
    .arith ("out", 0) (.mul (.slot (.mem "evals" 1)) (.slot (.mem "evals" 2))) ]

/-- The good order is well formed, so `Prog.holds` applies to it. -/
theorem goodProg_wf : Prog.wf exLayout exD0 exK0 goodProg = true := by decide
/-- The bad order is refused: after `tmp[0]` is written, `evals[1]` is not in `D`. -/
theorem badProg_not_wf : Prog.wf exLayout exD0 exK0 badProg = false := by decide

end Proto
