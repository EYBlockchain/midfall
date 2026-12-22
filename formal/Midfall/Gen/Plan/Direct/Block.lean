import Midfall.Gen.Main
import Midfall.Gen.Plan.Key

/-!
# Midfall.Gen.Plan.Direct.Block: what the direct quotient adds to the two contracts

## Purpose
The quotient can be evaluated in two ways. The first is a program in the key's payload that an
interpreter in the verifier runs (`Midfall.Gen.Quotient.QuotientParts`). The second, the *direct*
one, has no program: every gate identity is a Yul function of its own. This file has the type of
what the second one prints. It is the interface between its compiler (`Direct.Parts`) and the rest
of the generator, which puts the pieces into their places. Layer 3 (`Gen`) of SPEC §5.3; design: ADR
0009.

## Main definitions
* `TableWord`: a word of the constant table in the key's payload, with its comments.
* `DirectBlock`: the pieces. `DirectBlock.section`, `DirectBlock.code`: the same in the form that
  the rest of the generator takes for either quotient.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
Nothing.

## References
Rust: `src/lowering/quotient_direct.rs` (`DirectQuotientRendering`) and
`src/lowering/quotient_numerator/direct/mod.rs` (`TableWord`) on the branch `quotient-hybrid`,
commit `d5a7e306`. The pin does not have them. PLAN §3, decision 107;
`docs/adr/0009-the-direct-quotient-is-a-proved-option.md`.
-/
set_option autoImplicit false

namespace Midfall.Gen.Direct
open Midfall.Ir

/-- **A word of the constant table**, which the key's payload has after the header. The code reads
    it with `mload`. -/
structure TableWord where
  /-- The word. -/
  val : Nat
  /-- The comment after its `mstore` in the key contract. -/
  label : String
  /-- The comment lines before it. -/
  heads : List String := []
  deriving Repr

/-- **The direct quotient**, as printed. -/
structure DirectBlock where
  /-- The named constants, at the end of the verifier's section of constants. -/
  consts : List SolConst
  /-- The functions of the gate identities. -/
  ids : List PFn
  /-- The helpers. -/
  helpers : List PFn
  /-- The functions of the permutation argument, the lookups and the trash arguments. -/
  fams : List PFn
  /-- The section, one block with its comments. -/
  block : PCode
  /-- The constant table. -/
  words : List TableWord

/-- **The verifier's part.** The functions have a comment before all of them, an empty line after
    each identity's and one before each argument's. -/
def DirectBlock.section (B : DirectBlock) : QuotientSection where
  early :=
    [([.blank, .spaces 4,
       c' "===============================================================",
       c' "Direct quotient lowering: identity functions, helpers and argument families.",
       c' "Called by the batched identity numerator section below (see its header).",
       c' "==============================================================="], [])] ++
    B.ids.flatMap (fun f => [([], [f]), ([.spaces 12], [])]) ++ [([], B.helpers)] ++
    B.fams.map fun f => ([.spaces 12], [f])
  afterEarly := [.blank]
  intro := [.blank, .spaces 4]
  code := B.block
  consts := B.consts

/-- **The key contract's part**: the table, no program and no certificate. -/
def DirectBlock.code (B : DirectBlock) : QuotientCode where
  consts := B.words.map (·.val)
  program := ⟨#[]⟩
  certHash := 0
  notes := B.words.map fun w => (w.heads, w.label)

end Midfall.Gen.Direct
