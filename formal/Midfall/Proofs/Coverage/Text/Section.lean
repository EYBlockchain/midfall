import Midfall.Gen.Main
import Midfall.Proofs.Coverage.Text.Code

/-!
# Midfall.Proofs.Coverage.Text.Section: what the text test asks of the quotient's part

## Purpose
The generator has two planners for the quotient, the interpreter and the direct quotient. The proof
that the whole contract passes the text test does not look at either: it takes the facts of this
file. Layer: coverage (SPEC §3).

## Main definitions
* `SectionText m code cert Q`: the constants, the functions, the block and the comments of the
  quotient's part `Q` pass the test in the contract with the memory map `m`.

## Main statements
* `SectionText.table`: the table in the record is `tab` with the quotient's constants at its end.

## Proof strategy
A definition; the one theorem holds by evaluation.

## Assumptions
None.

## Not covered
That the two planners' parts satisfy it: `vm_text` (`Text/Main.lean`) for the interpreter,
`direct_text` (`Text/Direct/Main.lean`) for the direct quotient.

## References
SPEC §9 ("Text"); `Midfall/Gen/Main.lean` (`QuotientSection`), `Midfall/Gen/Printable.lean`; PLAN
§3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Midfall.Gen Midfall.Ir Midfall.Spec.Text

/-- **The quotient's part `Q` can be printed and read back** in the contract with the memory map
    `m`, the hash `code` of the key contract and the hash `cert` of the certificate. The table of
    constants is the contract's own list with `Q.consts` at its end. -/
structure SectionText (m : LayoutPlan) (code cert : Nat) (Q : QuotientSection) : Prop where
  /-- The constants. -/
  consts : ConstsOk Q.consts
  /-- The functions. -/
  fns : ∀ f ∈ Q.fns, fnOk (asmTable (declared m code cert ++ Q.consts.map entryOf)) f = true
  /-- The block. -/
  code : codeOk (asmTable (declared m code cert ++ Q.consts.map entryOf)) true Q.code = true
  /-- The comments before the groups of functions. -/
  early : ∀ g ∈ Q.early, g.1.all (triviaOk true) = true
  /-- The comments after them, and before the last functions. -/
  between : (Q.afterEarly ++ Q.intro).all (triviaOk true) = true
  /-- The comment that continues the last line of the functions. -/
  glue : ∀ s ∈ Q.glue, noteOk s = true

/-- The table of the record is the contract's table with the quotient's constants at its end. -/
theorem SectionText.table {m : LayoutPlan} {code cert : Nat} {Q : QuotientSection}
    (h : SectionText m code cert Q) :
    asmTable (declared m code cert ++ Q.consts.map entryOf) = tab m code cert h.consts.more := rfl

end Midfall.Proofs.Coverage.Text
