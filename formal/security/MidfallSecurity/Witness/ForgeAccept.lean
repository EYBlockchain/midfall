import MidfallSecurity.Witness.FullLit

/-!
# Witness.ForgeAccept: an accepted proof of a false statement under a known secret

## Purpose
Layer I (non-vacuity, T8), task W2.I5 of `DELEGATION.md` §3. The statement `instFalse =
[4, 9, 17]` is false for the joint circuit (17 is not a square modulo 7681, `not_square_17`),
yet the verifier accepts a proof of it when the prover knows the setup secret `tau` (SPEC §4.2,
V7: T3's root disjunct is needed). The falsifier of `SrsOf` is in `SrsForge.lean`; each module
holds one kernel check, because the kernel's memory grows across the checks of a module
(chapter I §3).

## Main definitions
None.

## Main statements
* `forged_accepts_lit`: the verifier accepts `forgedLit` for `instFalse` under `params`.

## Proof strategy
`decide +kernel` on the Boolean test, as `GateAccept.lean`.

## Assumptions
None. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## References
SECURITY-SPEC §4.2, §8 V3, V7; chapter `docs/security/I-nonvacuity.md`.
-/

set_option autoImplicit false

namespace Midfall.Security.Witness

open Midfall Midfall.Halo2

/-- **In words.** With the setup secret known, the trapdoor openings of `forgedLit` make the
    Reference verifier accept the false statement `instFalse` for the joint key.
    **Hypotheses.** None.
    **Does not say** that `forgedLit` is the fixture's output (`FullLit.msgsForged_eq`), nor
    anything about a prover who does not know `tau`.
    **Used by** `Stated.forgery_accepts`. -/
theorem forged_accepts_lit :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity params (setupOf true true true).vk
      instFalse forgedLit = .ok () :=
  -- strategy: kernel evaluation of the Boolean test, then `ok_of_isOk`
  ok_of_isOk (by decide +kernel)

end Midfall.Security.Witness
