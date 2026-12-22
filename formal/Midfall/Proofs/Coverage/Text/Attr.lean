import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# Midfall.Proofs.Coverage.Text.Attr: the simp set of the text test

## Purpose
Declares the simp attribute `text_ok`: the rules with which `simp` goes through a tree and turns the
test that it can be printed and read back (`cstsOk`, `Midfall.Gen.Printable`) into the equations
that are left, one for each named constant. The declaration is alone in this file because a simp
attribute cannot be used in the file that declares it. Layer: coverage (SPEC §3).

## Main definitions
* `text_ok`: the simp attribute.

## Main statements
None.

## Proof strategy
Not applicable.

## Assumptions
None.

## References
`docs/COVERAGE.md` §3. The members are tagged where they are stated, in the other files of
this folder.
-/

/-- The rules for the test of the printed text: trees, names, comments, numbers. -/
register_simp_attr text_ok
