import Midfall.Proofs.Main
import Midfall.Proofs.Text.Unique

/-!
# Midfall.Proofs.TextHeadline: the headline about the two printed texts

## Purpose
`Statements.CertifiedText` for `Midfall.gen`: the headline with the strings as its subject. A
reader who takes the two Solidity texts that the generator printed, reads them with the trusted
reader, and links the key contract that the key's text describes, gets the headline for the
contract made of what was read. Before this file the reader had to put three theorems together
(`gen_certified`, `gen_printedText`, `gen_onlyTrees`); this file does it once.

## Main statements
* `gen_certifiedText`: `Statements.CertifiedText gen`.

## Proof strategy
What the reader finds is what the theorems speak of. `gen_onlyTrees` says that the verifier's text
reads to one frame, and that the only blocks with its tokens are `A.headGuard` and `A.main`.
`gen_printedText` says that the key's text reads to `A.payload`. So the two clauses about the chain
state are `Linked A W`, the contract built from the blocks is `Shell.code A fmp`, and
`gen_certified` applies.

## Assumptions
None beyond those of the statement.

## Not covered
That solc reads the texts as `Midfall.Spec.Text` does: trusted (its module docstring says why it
should be believed).

## References
PLAN §3, decision 117; `docs/design/22-assessment.tex` ("The headline speaks of trees").
-/
set_option autoImplicit false

namespace Midfall.Proofs
open Midfall Midfall.Spec

/-- **`CertifiedText` for the certified generator.** Read the two texts that `gen` printed; any
    blocks with the tokens the reader finds, and a key contract holding the bytes the reader finds,
    make a contract that returns `true` on a call exactly when the call carries no value and the
    Rust verifier accepts, outside the three excluded events. -/
theorem gen_certifiedText : Statements.CertifiedText gen := by
  -- Strategy: identify the frame, the two blocks and the payload with the generator's own, then
  -- apply the headline.
  intro S H I A fmp W P call hgen fr head main payload hfr hhead hmain hkey hcode hone hS hx hfmp
  obtain ⟨fr', hfr', hh, hm⟩ := Text.Unique.gen_onlyTrees hgen
  obtain ⟨-, hk⟩ := Text.gen_printedText H I A hgen
  rw [hfr] at hfr'
  cases Option.some.inj hfr'
  have e1 : head = A.headGuard := (hh head).1 hhead
  have e2 : main = A.main := (hm main).1 hmain
  have e3 : payload = A.payload := Option.some.inj (hkey.symm.trans hk)
  subst e1 e2 e3
  exact gen_certified S H I A fmp W P call hgen ⟨hcode, hone⟩ hS hx hfmp

end Midfall.Proofs
